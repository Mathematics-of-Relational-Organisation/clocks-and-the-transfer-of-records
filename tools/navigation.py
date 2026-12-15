"""Typeset the series reading aids. The source inventory is authoritative."""
import re
from collections import Counter

from index import CLAIM

# Keep cross-references outside maths, bibliography locators, code and URLs.
SAFE = re.compile(r"(\\\(.*?\\\)|\\\[.*?\\\]|\\(?:texttt|url|path)\{[^{}]*\}|"
                  r"\\href\{[^{}]*\}\{[^{}]*\}|\\hyperlink\{bib-\d+\}\{(?:\\mbox\{.*?\}|[^{}]*)\})", re.S)
HEADING = re.compile(r"^\\(?:sub){0,2}section\{(.+?)\}\\label\{([^{}]+)\}", re.M)
ADDRESS = re.compile(r"^(\d+(?:\.\d+)*|[AB]\.\d+)(?:\. | )")
STATEMENT = re.compile(r"^(?:\\textcolor\{accent\}\{)?\\textbf\{(\w+) ([A-Z]\.\d+) \(")
CROSS = re.compile(r"(?<![\w.])([CDMORST]\.[1-9]\d*)(?!\w)")
SECTION = re.compile(r"(§§?|[Ss]ections? |Appendix (?=[AB]\.))((?:[AB]|\d+)(?:\.\d+)*)(?:--((?:[AB]|\d+)(?:\.\d+)*))?(?!\w)")
FIGURE = re.compile(r"Figure ([IVX]+\.\d+)")


def result_index(entries):
    """Both the printed page number and its link come from the TeX label."""
    lines = [r"\begingroup\small\sffamily",
             r"\setlength{\tabcolsep}{0pt}\renewcommand{\arraystretch}{1.04}",
             r"\begin{longtable}{@{}p{.10\linewidth}p{.16\linewidth}p{.66\linewidth}r@{}}",
             r"\toprule\textbf{ID} & \textbf{Kind} & \textbf{Title} & \textbf{Page}\\\midrule\endhead",
             r"\bottomrule\endfoot"]
    def order(ident):
        chapter, number, suffix = re.fullmatch(r"([A-Z]|\d+)\.(\d+)([a-z]?)", ident).groups()
        return (int(chapter) if chapter.isdigit() else chapter, int(number), suffix)

    for ident in sorted(entries, key=order):
        kind, title = entries[ident]
        if re.search(r"[$#%&{}_\\]", title):
            raise ValueError("Supply a plain-text index title for " + ident)
        lines.append(rf"\hyperref[res-{ident}]{{\textbf{{{ident}}}}} & {kind} & "
                     rf"\hyperref[res-{ident}]{{{title}}} & \pageref{{res-{ident}}}\\")
    return "\n".join(lines + [r"\end{longtable}\endgroup"])


def navigate(tex, source):
    if re.search(r"(?m)^\*Figure [IVX]+\.\d+\..+\*\n\S", source):
        raise ValueError("Separate every caption from the following paragraph")
    entries = {}
    for line in source.splitlines():
        if match := CLAIM.match(line):
            kind, key, title = match.groups()
            if key in entries:
                raise ValueError("Duplicate address " + key)
            entries[key] = kind, title
    front, sep, main = tex.partition(r"\begin{document}")
    body, refs, tail = main.partition(r"\section{References}")
    if not sep or not refs or body.count("BOOKRESULTINDEX") != 1:
        raise ValueError("Unexpected book structure")
    headings = {}
    for title, anchor in HEADING.findall(body):
        if m := ADDRESS.match(title):
            if m[1] in headings:
                raise ValueError("Duplicate numbered heading " + m[1])
            headings[m[1]] = anchor
    anchors, figures, counts = Counter(), Counter(), Counter()

    def link_section(m):
        prefix = m.string[max(0, m.start()-36):m.start()]
        if re.search(r"(?:Volume [IV]+|Introduction)[, ]+$|\[\d+,\s*$", prefix):
            return m[0]

        def target(num):
            if num not in headings:
                return num
            counts["section"] += 1
            return rf"\hyperref[{headings[num]}]{{{num}}}"

        return m[1] + target(m[2]) + ("--" + target(m[3]) if m[3] else "")

    def result(m):
        if m[1] not in entries:
            return m[0]
        counts["result"] += 1
        return rf"\hyperref[res-{m[1]}]{{{m[1]}}}"

    def references(chunk):
        chunk = SECTION.sub(link_section, chunk)
        chunk = CROSS.sub(result, chunk)
        return FIGURE.sub(lambda m: rf"\hyperref[fig-{m[1]}]{{{m[0]}}}", chunk)

    def line(s):
        if HEADING.match(s):
            if s.startswith(r"\section{Part "):
                return r"\noindent{\color{accent}\rule{\linewidth}{1.1pt}}\par\nobreak" + "\n" + s
            return s
        prefix = ""
        if m := STATEMENT.match(s):
            ident = m[2]
            if ident not in entries or entries[ident][0] != m[1]:
                raise ValueError("Unexpected theorem heading " + m[0])
            anchors[ident] += 1
            prefix = rf"\leavevmode\phantomsection\label{{res-{ident}}}" + m[0]
            s = s[m.end():]
        if s.startswith(r"\bookfigure{"):
            m = FIGURE.search(s)
            if not m:
                raise ValueError("Missing figure number")
            figures[m[1]] += 1
            return s[:m.start()] + rf"\phantomsection\label{{fig-{m[1]}}}" + s[m.start():]
        return prefix + references(s)

    # Split at protected spans before scanning the prose. Never process
    # generated index rows or new labels as references.
    parts = SAFE.split(body)
    for k in range(0, len(parts), 2):
        parts[k] = "\n".join(line(s) for s in parts[k].split("\n"))
    if anchors != Counter(entries.keys()):
        raise ValueError(f"Missing or repeated result labels: {Counter(entries.keys())-anchors}, "
                         f"{anchors-Counter(entries.keys())}")
    if figures != Counter(re.findall(r"^\*Figure ([IVX]+\.\d+)\.", source, re.M)):
        raise ValueError("Figure labels differ")
    body = "".join(parts).replace("BOOKRESULTINDEX", result_index(entries))
    print("Linked", len(entries), "results,", len(figures), "figures and",
          dict(counts), "body references")
    return front + sep + body + refs + tail
