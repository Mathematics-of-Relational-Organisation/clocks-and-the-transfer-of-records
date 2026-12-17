# Proof guide for Clocks and the Transfer of Records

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

## Reading the evidence

Begin with the [manuscript](../clocks-and-the-transfer-of-records.md) and the [page index](../results.csv). The [statement index](Statements.md) gives the type, assumptions and source of each selected Lean theorem. The [selection](selection.tsv) records its scope. A module beside an entry can establish a supporting step. Chapter references apply to an argument across the chapter.

The [module list](modules.tsv) assigns every source to a package. The [audit](verification.json) covers the loaded packages and includes generated declarations. Its totals overlap those of earlier volumes. The [paths](paths.json) record specific edges checked in declaration types or proof terms. The kernel replay uses the same Lean implementation on a clean base. It cannot assess the translation from the mathematical argument to the formal statement.

## Results

| Result | Series ID | Page | Selected support |
|---|---|---:|---|
| 1.1 · Synchronisation underdetermination | T.3 | 5 | MroClocks.SignalTiming |
| 1.2 · Conditional evolution and invariant records | T.4 | 6 | MroClocks.ConditionalClock |
| 1.3 · History access | T.5 | 7 | See text or cited result |
| 1.4 · Present-state history ambiguity | C.9 | 7 | See text or cited result |
| 1.5 · Finite intrinsic counter | T.6 | 8 | See text or cited result |
| 1.6 · Counter and registration criteria | T.7 | 8 | See text or cited result |
| 1.7 · Finite counter error | T.16 | 11 | See text or cited result |
| 2.1 · Sharp conditional ranges with retained records | T.20 | 12 | See text or cited result |
| 2.2 · Complete native receiving-law range | T.21 | 14 | MroClocks.OperationalIdentification |
| 2.3 · Isolation and repetition do not select a receiving law | T.22 | 19 | See text or cited result |
| 2.4 · Continuation from the first probability | T.41 | 20 | See text or cited result |
| 2.5 · Conditional commonality | T.23 | 21 | See text or cited result |
| 2.6 · Matched native clock records with different conditional laws | T.24 | 22 | MroClocks.RelationalClockSelection |
| 2.7 · Sharp conditional comparison | T.25 | 25 | MroClocks.RelationalClockSelection |
| 3.1 · Positive completion and common conditional queries | O.62 | 26 | MroClocks.RelationalPrediction |
| 3.2 · Common receiver conditions with an unresolved source | O.63 | 28 | MroClocks.RelationalPrediction |
| 3.3 · Funded wait, record and recovery cycle | O.64 | 29 | DistinctionsDynamics.ClockRecovery |
| 3.4 · Finite history capacity | T.26 | 32 | MroClocks.RecordCapacity |
| 3.5 · Pure reset and the complete rest register | T.27 | 33 | See text or cited result |
| 3.6 · No new exact plateau under one finite native family | T.28 | 33 | See text or cited result |
| 3.7 · Native execution of a supplied finite programme | T.29 | 34 | DistinctionsDynamics.AutonomousProgram, MroClocks.ControllerWindow |
| 4.1 · Delayed receipt and return | R.58 | 36 | Bound, Orbit, Sharp |
| 4.2 · Recomputed local realisation | R.59 | 38 | Native, Passage |
| 4.3 · Which links act at the bound | R.60 | 39 | Budget, Orbit |
| 4.4 · Accumulation of intermediate records | R.61 | 40 | Modes |
| 5.1 · Reflection at a complete real state | T.30 | 42 | Reflection |
| 5.2 · A perfect local record with opposite onward currents | T.31 | 42 | Applications.Delivery, Current, Reflection |
| 5.3 · Information sufficient for every later occupation probability | T.32 | 45 | Applications.Delivery |
| 5.4 · Calibration without a measured writing angle | T.34 | 48 | Applications.InternalCalibration |
| 5.5 · Prediction from overlapping clock reports | T.35 | 49 | Applications.InternalCalibration |
| 5.6 · A sharp phase test and a later forecast | T.36 | 50 | Applications.InternalCalibration |
| 5.7 · A readable completion flag | T.37 | 51 | Applications.InternalCalibration |
| 6.1 · Two independent local decisions | T.33 | 53 | Handoff, LocalCue, MemorySize, Readings |
| 6.2 · Fixed and adaptive tests for the binary future | T.38 | 59 | Applications.Routes.Common, Applications.Routes.Information, MroClocks.Receiver |
