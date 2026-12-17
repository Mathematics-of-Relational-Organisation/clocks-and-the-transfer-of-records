**Unified Lean library.** The library covers all eight volumes and the paper *Mathematics of Relational Organisation*. The [claim index](https://github.com/Mathematics-of-Relational-Organisation/relational-organisation-lean-formalisation/blob/v1.0.0/claims.tsv) links all 34 entries in Volume VI to formal statements. For example, look up VI 4.1 in [version 1.0.0](https://doi.org/10.5281/zenodo.25309815). At equality in the delay bound the proof determines the full receipt and return curve. Read the precise hypotheses and checked step for each entry.

## Companion for Volume VI

The selections, counts and descriptions of written arguments below refer to [the software for this edition](https://doi.org/10.5281/zenodo.25312610).

The [statement index](Statements.md) lists 408 declarations. Of these, 142 support specific steps in 23 numbered entries. The other 266 are grouped by chapter as related calculations. The remaining 11 numbered entries rely on the manuscript or the cited results.

- In §1.4, `aggregate_reliability` bounds the weight of reports outside the list under perfect registration. Theorem 1.7 derives its error bound from the Gram matrix in the text.
- The proof of Theorem 2.2 uses the prefix product identity. The text constructs the chronological sequence of native acts. The orbit extrema in Theorem 2.1 and the fixed-phase argument in Theorem 2.3 are proved in the manuscript.
- In Proposition 5.7 the reader has access to the chosen pointer levels. The writer calculation assumes this access when interpreting the outcome probabilities.
- In Proposition 6.1, `Readings` checks the two words and the 56-block cycle. `LocalCue` and `MemorySize` cover the local decisions and the four-state and three-state bounds. The masked observation windows in `Readings` concern a different task.
- In Theorem 6.2, `MroClocks.Receiver` checks the period and the separating codes for trials at chosen horizons. The text proves the lower bounds.

The [audit record](verification.json) covers the distributed Lean sources, including the corrected cross-references in seven local modules. The kernel replay checked 13,467 logical declarations across 336 modules, including the four prerequisite packages. The examples for the binary exchange time, the sector flag and the two return tests run separately with `make examples`.

The [result addresses](addresses.tsv) include the former identifiers, printed numbers, pages and supporting modules. See also the [equation numbers](equations.tsv), [section numbers](sections.tsv) and [citations of earlier volumes](prerequisites.tsv).
