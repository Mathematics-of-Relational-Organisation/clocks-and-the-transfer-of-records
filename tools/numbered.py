"""Use the series navigation with local chapter numbers for results and equations."""
import re
import navigation
from index import THEOREM_PAIR

KINDS = "Theorem Proposition Definition Corollary Lemma Remark Construction Example".split()
# In this volume 2.1, §2.1 and (2.1) have distinct destinations. Require a
# result kind before linking numbers. Protect all external citation locators.
navigation.STATEMENT = re.compile(r"^(?:\\textcolor\{accent\}\{)?\\textbf\{(\w+) (\d+\.\d+) \(")
navigation.CROSS = re.compile("(?:" + "|".join(f"(?<={k} )" for k in KINDS) + r")(\d+\.\d+)\b")
navigation.SAFE = re.compile(
    r"(\[\\hyperlink\{bib-\d+\}\{\d+\}, [^\]\n]+\]|" + navigation.SAFE.pattern[1:], re.S
)


def space_table(match):
    """Allow the eye to follow a comparison across a full row."""
    header, sep, rows = match[0].partition(r"\endlastfoot")
    if not any(title in header for title in ("Task", "Record in the companion", "Results in that volume")):
        return match[0]
    header = re.sub(r"(?m)^([A-Z][a-z ]+)$", r"\\textbf{\1}", header)
    rows = rows.replace("\\\\\n", "\\\\\n\\addlinespace[5pt]\n")
    return header + sep + rows


def navigate_book(tex, source):
    tex = navigation.navigate(tex, source)
    tex = re.sub(r"(?s)\\begin\{longtable\}.*?\\end\{longtable\}", space_table, tex)
    # Keep whole chapters together in the two-page contents, including the
    # back matter. Leave the common typesetting template shared by the series.
    tex = tex.replace(r"\renewcommand{\tableofcontents}{{\small",
                      r"\renewcommand{\tableofcontents}{{\normalsize")
    tex = tex.replace(r"\setstretch{0.96}", r"\setstretch{1.10}")
    tex = tex.replace(r"\section{4. ", r"\addtocontents{toc}{\protect\newpage\protect\section*{Contents continued}}" + "\n" + r"\section{4. ")
    tex = tex.replace(r"\toprule\textbf{ID}", r"\toprule\textbf{No.}")
    body, heading, tail = tex.partition(r"\section{References}")
    tags = set(re.findall(r"\\tag\{([\d.]+)\}", body))
    body = re.sub(r"\\tag\{([\d.]+)\}", lambda m: m[0] + rf"\label{{eq-{m[1]}}}", body)
    # Restrict to prose. A decimal in a formula may be a number, not an address.
    def equation(match):
        number = match[1]
        if number not in tags:
            raise ValueError("Missing equation " + number)
        return rf"\hyperref[eq-{number}]{{({number})}}"

    def theorem_pair(match):
        links = [rf"\hyperref[res-{n}]{{{n}}}" for n in match.groups()]
        return "Theorems " + " and ".join(links)

    front, start, main = body.partition(r"\section{Abstract}")
    parts = navigation.SAFE.split(main)
    for k in range(0, len(parts), 2):
        parts[k] = THEOREM_PAIR.sub(theorem_pair, parts[k])
        parts[k] = re.sub(r"\((\d+\.\d+)\)", equation, parts[k])
    return front + start + "".join(parts) + heading + tail
