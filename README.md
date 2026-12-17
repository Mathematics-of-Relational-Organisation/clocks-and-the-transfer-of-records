# Clocks and the Transfer of Records

*Conditional histories, delayed delivery and recognition*

**Serdar Yaman** · [ORCID 0009-0005-8060-5126](https://orcid.org/0009-0005-8060-5126) · The Mathematics of Relational Organisation · Volume VI · Review edition · December 2026

[Read the PDF](clocks-and-the-transfer-of-records.pdf) · [Manuscript](clocks-and-the-transfer-of-records.md) · [Notation](CONVENTIONS.md) · [Sections](sections.csv) · [Result index](results.csv) · [Proofs](proofs/README.md) · [GitHub repository](https://github.com/Mathematics-of-Relational-Organisation/clocks-and-the-transfer-of-records)

Can a participant recognise when a record arrives and when it should pass the record on? We compare a conditional history inside one state with a sequence of actual registrations. Delayed perfect delivery at a sharp variance bound fixes a receiving curve. In a four-site relay all site probabilities can agree at two extents with opposite onward currents. A joint reading recovers the trajectory for a specified continuation. A finite contact network then separates recognising a handover from querying a probability at chosen instants.

## Changes in version 1.0.1

Theorem 4.3 now specifies that equality in the total-weight bound occurs at the first perfect receipt. Later perfect receipts on the same two-link graph take longer and give a strict inequality. The numbering and page references are unchanged.

## Unified Lean formalisation

The [Lean library](https://github.com/Mathematics-of-Relational-Organisation/relational-organisation-lean-formalisation) covers the eight volumes and the paper *Mathematics of Relational Organisation*. Its [claim index](https://github.com/Mathematics-of-Relational-Organisation/relational-organisation-lean-formalisation/blob/v1.0.0/claims.tsv) links all 34 numbered entries here to formal statements. The selection may establish a definition, an example, a supporting step or the stated result under its hypotheses. Entry 1.5 defines a counter. The [scope guide](https://github.com/Mathematics-of-Relational-Organisation/relational-organisation-lean-formalisation/blob/v1.0.0/SCOPE.md) describes the distinctions.

**Volume VI, 4.1.** At equality in the delay bound the proof determines the full receipt and return curve. In a checkout of [the library, version 1.0.0](https://doi.org/10.5281/zenodo.25309815), run

```sh
python3 -B tools/review.py --entry VI 4.1
```

The [entry point for this book](https://github.com/Mathematics-of-Relational-Organisation/relational-organisation-lean-formalisation/blob/v1.0.0/RelationalOrganisation/Clocks/All.lean) imports its prerequisites within the unified library. For a result from that library, cite its declaration and [DOI 10.5281/zenodo.25309815](https://doi.org/10.5281/zenodo.25309815). The local `lean/` directory, proof selections and replay counts below describe the [volume companion](https://doi.org/10.5281/zenodo.25312610).

## Reading the argument

Read first — Volume IV · [*Records and Prediction*](https://doi.org/10.5281/zenodo.25220276).

Theorem 1.2 describes a conditional history. Construction 3.3 shows what it takes to write and retain one. Compare the two visits in Figure VI.4 with the extra reading in Theorem 5.3. Proposition 6.1 asks how a participant can recognise the opportunity to act. Table VI.1 brings these tasks together.

| Chapter | First entry | Page |
|---|---|---:|
| 1 · Ordering and conditioning a history | Proposition 1.1 | 5 |
| 2 · What a clock can predict | Theorem 2.1 | 12 |
| 3 · Recording, recovery and renewal | Theorem 3.1 | 26 |
| 4 · Delayed delivery and the return law | Theorem 4.1 | 36 |
| 5 · Where will a received distinction go next? | Proposition 5.1 | 42 |
| 6 · Recognising and testing a handover | Proposition 6.1 | 53 |

The [result addresses](proofs/addresses.tsv) pair the earlier identifiers with the 34 printed numbers and pages. The [equation numbers](proofs/equations.tsv) and [section numbers](proofs/sections.tsv) track the other changes. The [prerequisite table](proofs/prerequisites.tsv) lists 54 results used from Volumes I–IV in the same order as their indexes.

## Evidence and reproduction

The 71-page manuscript has 34 numbered entries and four figures. The [proof guide](proofs/README.md) separates written arguments from formal support. The [statement index](proofs/Statements.md) gives the exact types of 408 selected theorems. The [Lean package](lean/README.md) contributes 48 local modules. The [kernel audit](proofs/verification.json) covers 336 modules and 13,467 logical declarations including prerequisites and generated terms.

The [examples](examples/checks.py) check counter coverage, the shortest exchange tick, clock readings, work recovery with and without the sector flag, cyclic means, pointer access and the three calibration rows. They reproduce the contact search, test all 27 triples and both query codes, and compare return criteria on 162 live inputs for each of five orders. They also reconstruct the marked midpoint contrast and check the false-silence probability on the 18 specified nonreturns. The [repeated word](examples/comparisons.py) and [relay curve](tools/current.py) have separate checks.

The PDF, Markdown and [examples](examples/checks.py) can be used separately. For a local file check and the examples, run these commands in this directory with Python 3.10 or later.

~~~sh
python3 -B tools/release.py
make examples
~~~

For the full verification, unpack the software archives for Volumes I–IV listed below beside this directory. Keep the directory names and versions in [DEPENDENCIES.json](DEPENDENCIES.json). Install Make, Poppler and the Lean toolchain specified in [lean-toolchain](lean/lean-toolchain). Run these commands here to obtain the pinned Mathlib caches in dependency order and check all five packages.

~~~sh
(cd ../what-present-relations-determine/lean && lake exe cache get)
(cd ../distinctions-in-relation/lean && lake exe cache get)
(cd ../native-dynamics-and-reachability/lean && lake exe cache get)
(cd ../records-and-prediction/lean && lake exe cache get)
(cd lean && lake exe cache get)
make check
~~~

Use `make pdf` with Pandoc, XeLaTeX and Poppler to regenerate the PDF and page indexes in a working copy. Check the [distributed files](SHA256SUMS) before typesetting. The [environment](ENVIRONMENT.md) records the reference toolchain.

## Citation and reuse

Serdar Yaman, *Clocks and the Transfer of Records — Conditional histories, delayed delivery and recognition*. The Mathematics of Relational Organisation · Volume VI, review edition, December 2026. [10.5281/zenodo.25312606](https://doi.org/10.5281/zenodo.25312606)

For a formal claim, cite the section or result number, the Lean declaration and the [formal companion](CITATION.cff), version 1.0.1. [10.5281/zenodo.25312610](https://doi.org/10.5281/zenodo.25312610)

Use the exact sibling editions in [the dependency manifest](DEPENDENCIES.json). The digests refer to the corresponding `SHA256SUMS` files.

- Volume I · `what-present-relations-determine` · 1.0.0 · [Companion ZIP](https://doi.org/10.5281/zenodo.25184290)
- Volume II · `distinctions-in-relation` · 1.0.0 · [Companion ZIP](https://doi.org/10.5281/zenodo.25186574)
- Volume III · `native-dynamics-and-reachability` · 1.0.0 · [Companion ZIP](https://doi.org/10.5281/zenodo.25219010)
- Volume IV · `records-and-prediction` · 1.0.0 · [Companion ZIP](https://doi.org/10.5281/zenodo.25220280)

The [reference environment](ENVIRONMENT.md) lists the build tools and external dependencies.

**© 2026 Serdar Yaman. All rights reserved.**

Readers may download and read this review edition for personal use. This permission excludes redistribution, republication and sale, including print-on-demand copies. Applicable legal exceptions and independent platform permissions remain unaffected. See the [personal reading terms](LICENSE-DOCS). Only the original Lean 4 and Python code is released under [Apache 2.0](LICENSE-CODE). See [licence scope](LICENSING.md).

## Authorship and use of AI

Serdar Yaman developed the framework, chose the research questions and directed the work. He used large language models and AI agents extensively to develop and refine mathematical definitions, theorem statements and proofs, to produce the Lean formalisations and to draft and revise the text. The author takes responsibility for the mathematics, software and interpretations.
