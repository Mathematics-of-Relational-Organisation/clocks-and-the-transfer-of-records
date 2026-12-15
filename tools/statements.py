"""Check the local proof map against the compiled declarations and the printed entries."""
import argparse
import csv
import io
import json
import re
from collections import defaultdict
from tempfile import TemporaryDirectory
from pathlib import Path
from verify import ROOT, REPORT, TOOLS, inventory, lean, metadata

PROOFS = ROOT / "proofs"
META = metadata(ROOT)


def table(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t" if path.suffix == ".tsv" else ","))


def store(path, contents, write):
    if write:
        path.write_text(contents)
    elif not path.is_file() or path.read_text() != contents:
        raise ValueError(f"Stale {path.name}. Inspect the changes before updating.")


def printed(selection, write):
    entries = table(ROOT / "results.csv")
    by_result = defaultdict(set)
    chapters = {r["heading"].split(".")[0] for r in table(ROOT / "sections.csv") if r["level"] == "2"}
    ids = {r["id"] for r in entries}
    for r in selection:
        if "Chapter " in r["context"]:
            if r["context"].split()[-1] not in chapters:
                raise ValueError(r["context"])
        for key in r["context"].split("Chapter ")[0].split():
            if key not in ids:
                raise ValueError(f"Unknown address {key}")
            by_result[key].add(r["module"])
    stream = io.StringIO()
    writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
    writer.writerow(["id", "number", "kind", "title", "page", "line", "modules"])
    lines = ["# Proof guide for " + META["title"], "",
             (PROOFS / "scope.md").read_text().strip(), "",
             "## Reading the evidence", "",
             "Begin with the [manuscript](../" + META["slug"] + ".md) and the [page index](../results.csv). "
             "The [statement index](Statements.md) gives the type, assumptions and source of each selected Lean theorem. "
             "The [selection](selection.tsv) records its scope. A module beside an entry can establish a supporting step. "
             "Chapter references apply to an argument across the chapter.", "",
             "The [module list](modules.tsv) assigns every source to a package. The [audit](verification.json) "
             "covers the loaded packages and includes generated declarations. Its totals overlap those of earlier volumes. "
             "The [paths](paths.json) record specific edges checked in declaration types or proof terms. "
             "The kernel replay uses the same Lean implementation on a clean base. It cannot assess the translation "
             "from the mathematical argument to the formal statement.", ""]
    if entries:
        lines += ["## Results", "", "| Result | Series ID | Page | Selected support |", "|---|---|---:|---|"]
    for r in entries:
        names = sorted(by_result[r["id"]])
        writer.writerow([r[field] for field in ("id", "number", "kind", "title", "page", "line")] + [" ".join(names)])
        help_text = ", ".join(f'{name}' for name in names) or "See text or cited result"
        lines.append(f'| {r["number"]} · {r["title"]} | {r["id"]} | {r["page"]} | {help_text} |')
    store(PROOFS / "addresses.tsv", stream.getvalue(), write)
    store(PROOFS / "README.md", "\n".join(lines).rstrip() + "\n", write)


def probe(selected):
    modules = inventory()[0]
    entries = table(PROOFS / "modules.tsv")
    if len(entries) != len(modules) or {r["module"]: r["package"] for r in entries} != modules:
        raise ValueError("Check the modules and package owners")
    for r in entries:
        f = ROOT.parent / r["package"] / r["source"]
        if not f.is_file() or f.stem != r["module"].split(".")[-1]:
            raise ValueError(f"Missing source for {r['module']}")
    targets = {r["declaration"]: r["module"] for r in selected}
    if len(targets) != len(selected):
        raise ValueError("Duplicate declaration in the local selection")
    if not targets:
        if META["volume"] != "Introduction":
            raise ValueError("No selected types")
        return {}, {}
    names = sorted(modules)
    code = "".join(f"import {m}\n" for m in names)
    code += (TOOLS / "Inspect.lean.in").read_text().replace(
        "MODULES", ", ".join(chr(96) + m for m in names))
    code += '\n#eval IO.println "BOOK_THEOREM_TYPES"\n'
    code += "".join(f"#check @{n}\n" for n in targets)
    with TemporaryDirectory(dir=ROOT) as tmp:
        path = Path(tmp) / "ProofMap.lean"
        path.write_text(code)
        output = lean("-R", tmp, path)
    head, marker, output = output.partition("BOOK_THEOREM_TYPES\n")
    if not marker:
        raise ValueError("No Lean output")
    facts = {n: (m, k, sorted(ax)) for m, n, k, ax, _ in map(json.loads, head.splitlines()) if k != "partial"}
    if len(facts) != json.loads(REPORT.read_text())["logical_declarations"]:
        raise ValueError("Declaration count differs from the kernel audit")
    pieces = re.split(r"(?m)(?=^@?(?:" + "|".join(map(re.escape, targets)) + r")\s*:)", output.strip())
    if pieces[0].strip() or len(pieces) != len(targets) + 1:
        raise ValueError("Unexpected number of theorem types")
    types, axioms = {}, {}
    for (name, owner), body in zip(targets.items(), pieces[1:]):
        if facts[name][:2] != (owner, "theorem") or body.split()[0].lstrip("@") != name:
            raise ValueError(f"Invalid theorem or owner {owner} / {name}")
        types[name] = body.strip()
        axioms[name] = facts[name][2]
    return types, axioms


def render(selection, types, axioms):
    lines = ["# Selected Lean statements", "", META["volume"] + " · " + META["title"], "",
             "The types expose implicit arguments. Each axiom list includes transitive dependencies. "
             "Paths start in the directory containing the sibling packages.", ""]
    if not selection:
        lines += ["The Introduction imports the eight volumes and adds no mathematical statements. "
                  "See the [concordance](../concordance.csv) for the individual proof guides.", ""]
    numbers = {r["id"]: r["number"] for r in table(ROOT / "results.csv")}
    grouped = defaultdict(list)
    for r in selection:
        grouped[r["module"], r["context"], r["scope"]].append(r["declaration"])
    mods = {r["module"]: r for r in table(PROOFS / "modules.tsv")}
    for (name, context, scope), names in grouped.items():
        mod = mods[name]
        source = mod["source"]
        label = (f"[Source](../{source})" if mod["package"] == META["slug"]
                 else f'Prerequisite source in {mod["work"]}')
        keys, marker, chapter = context.partition("Chapter ")
        entries = [numbers[key] for key in keys.split()]
        if marker:
            entries.append(marker + chapter)
        context = ", ".join(entries)
        lines += [f"## {context} · {name}", "", f'{label} · '+chr(96)+mod["package"]+"/"+source+chr(96),
                  "", scope, ""]
        for n in names:
            lines += ["~~~lean", types[n], "~~~", "", "Logical axioms · " + (", ".join(axioms[n]) or "none"), ""]
    return "\n".join(lines).rstrip() + "\n"


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--write", action="store_true")
    args.add_argument("--pages", action="store_true", help="use checked types to update only the page map")
    opt = args.parse_args()
    selection = table(PROOFS / "selection.tsv")
    if not opt.pages:
        types, axioms = probe(selection)
        store(PROOFS / "types.json", json.dumps(types, ensure_ascii=False, indent=2) + "\n", opt.write)
        store(PROOFS / "Statements.md", render(selection, types, axioms), opt.write)
    printed(selection, opt.write)
    print(META["volume"], "·", len(selection), "selected types ·", "page map" if opt.pages else "source owners and types checked")


if __name__ == "__main__":
    main()
