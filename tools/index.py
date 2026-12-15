"""Locate each numbered entry in the printed book and list all source headings."""
import argparse
import csv
import io
import json
from pathlib import Path
import re
import subprocess
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
CLAIM = re.compile(r"^\*\*([A-Za-z -]+) ((?:[A-Z]\.)?\d+(?:\.\d+)?[a-z]?) \((.+?)\)\.\*\*")
NUMBER = re.compile(r"^\*\*(?:Theorem|Proposition|Lemma|Definition|Remark|Example|Corollary|Construction) \S*\d")
THEOREM_PAIR = re.compile(r"\bTheorems (\d+\.\d+) and (\d+\.\d+)\b")
HEADING = re.compile(r"^(#{2,4}) (.*)")
RESULT_FIELDS = ["volume", "id", "number", "kind", "title", "page", "source", "line", "section"]
SECTION_FIELDS = ["volume", "level", "heading", "source", "line"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def save(path, fields, rows, write):
    buf = io.StringIO()
    out = csv.DictWriter(buf, fields, lineterminator="\n")
    out.writeheader()
    out.writerows(rows)
    if write:
        path.write_text(buf.getvalue())
    else:
        require(path.read_text() == buf.getvalue(), f"Stale {path.name}")


def inventory(directory):
    meta = json.loads((directory / "book.json").read_text())
    volume = meta["volume"]
    source = directory / (meta["slug"] + ".md")
    pdf = source.with_suffix(".pdf")
    text = subprocess.check_output(["pdftotext", "-layout", pdf, "-"], text=True)
    pages = unicodedata.normalize("NFKC", text).rstrip("\f").split("\f")
    require(all(len(page.strip()) > 90 for page in pages), f"Empty page in {pdf}")
    contents = source.read_text()
    for label in re.findall(r"^\*Figure ([0IVX]+\.\d+)\.", contents, re.M):
        captions = re.findall(r"(?m)^[ \t]*Figure " + re.escape(label) + r"\.", text)
        require(len(captions) == 1, "Missing or repeated caption " + label)
    # The series identifier survives changes to the printed chapter number.
    with (directory / "proofs/numbering.tsv").open() as fh:
        addresses = list(csv.DictReader(fh, delimiter="\t"))
    with (directory / "proofs/equations.tsv").open() as fh:
        equations = list(csv.DictReader(fh, delimiter="\t"))
    for rows in (addresses, equations):
        for field in ("id", "number"):
            require(len({r[field] for r in rows}) == len(rows), "Duplicate " + field)
    keys = {row["number"]: row for row in addresses}
    require(list(keys) == [m[2] for line in contents.splitlines() if (m := CLAIM.match(line))],
            "Manuscript order differs from proofs/numbering.tsv")
    tags = re.findall(r"\\tag\{(.*?)\}", contents)
    require(tags == [r["number"] for r in equations], "Equation map differs from manuscript")
    for chapter, body in re.findall(r"(?ms)^## (\d+)\. (.*?)(?=^## |\Z)", contents):
        statements = [m[2] for line in body.splitlines() if (m := CLAIM.match(line))]
        for group in (statements, re.findall(r"\\tag\{(.*?)\}", body)):
            require(group == [f"{chapter}.{n+1}" for n in range(len(group))],
                    "Nonsequential numbering in Chapter " + chapter)
    # Predecessor references have their own numerical addresses.
    prose = re.sub(r"\[\d+, [^]\n]+\]", "", contents.partition("## References")[0])
    prose = THEOREM_PAIR.sub(r"Theorem \1 and Theorem \2", prose)
    for kind, key in re.findall(r"\b(Theorem|Proposition|Definition|Corollary|Lemma|Remark|Construction|Example) (\d+\.\d+)", prose):
        require(key in keys and keys[key]["kind"] == kind, f"Invalid reference to {kind} {key}")
    # Resolve citations against the companion even when earlier volumes are
    # absent. The series check also compares the map with their result indexes.
    with (directory / "proofs/prerequisites.tsv").open() as fh:
        previous = list(csv.DictReader(fh, delimiter="\t"))
    for ref, name in (("1", "Volume I"), ("2", "Volume II"), ("3", "Volume III"), ("4", "Volume IV")):
        cited = {x for x in re.findall(r"\[" + ref + r", ([^\]\n]+)\]", contents.partition(
            "### Results used from earlier volumes")[0]) if not x.startswith("§")}
        mapped = [r["kind"] + " " + r["number"] for r in previous
                  if r["reference"] == ref and r["volume"] == name]
        require(set(mapped) == cited and len(mapped) == len(cited), "Check citations of " + name)
    with (directory / "proofs/sections.tsv").open() as fh:
        legacy = list(csv.DictReader(fh, delimiter="\t"))
    headings = re.findall(r"(?m)^### (\d+\.\d+) ", contents)
    require(len({r["former"] for r in legacy}) == len(legacy) and
            {section for r in legacy for section in r["current"].split()} == set(headings), "Check the section map")
    results, sections, span = {}, [], {}
    for number, line in enumerate(contents.splitlines(), 1):
        here = dict(volume=volume, source=source.name, line=number)
        if m := HEADING.match(line):
            level = len(m[1])
            span = {k: v for k, v in span.items() if k < level}
            span[level] = m[2]
            sections.append(dict(**here, level=level, heading=m[2]))
        entry = CLAIM.match(line)
        require(entry or not NUMBER.match(line), f"Unparsed label in {volume} at {number}")
        if not entry:
            continue
        kind, key, title = entry.groups()
        row = keys[key]
        require((kind, title) == (row["kind"], row["title"]), "Outdated address for " + key)
        prefix = re.escape(title.split()[0].split("-")[0])
        pattern = re.compile(re.escape(kind) + r"\s+" + re.escape(key) + r"\s*\(\s*" + prefix)
        hits = [j for j, page in enumerate(pages, 1) if pattern.search(page)]
        require(len(hits) == 1 and key not in results, f"Ambiguous location for {volume} {key} {hits}")
        results[key] = dict(**here, kind=kind, id=row["id"], number=key, title=title, page=hits[0], section=" / ".join(span.values()))
    if volume != "Introduction" and meta.get("focus") is not None:
        # The printed index is generated from TeX labels. Compare it against
        # an independent search for the headings in the typeset body.
        index = unicodedata.normalize("NFKC", text).rsplit("\nIndex of results\n", 1)[-1].partition("\nReferences\n")[0]
        rows = re.findall(r"(?m)^[ \t]*(\d+\.\d+)[ \t]+(\w+)[ \t]+([^\n]+?)[ \t]+(\d+)[ \t]*$", index)
        printed = [(key, kind, " ".join(title.split()), page) for key, kind, title, page in rows]
        expected = [(key, entry["kind"], entry["title"], str(entry["page"]))
                    for key, entry in results.items()]
        require(printed == expected, "Check printed index order, titles and result pages")
    print(f"{volume} · {len(pages)} pages · {len(results)} numbered entries · {len(sections)} headings")
    return list(results.values()), sections


def update(directory,write=False):
    rows, sections = inventory(directory)
    save(directory / "sections.csv", SECTION_FIELDS, sections, write)
    save(directory / "results.csv", RESULT_FIELDS, rows, write)
    return rows

if __name__=="__main__":
    import sys
    update(Path.cwd(),"--write" in sys.argv)
