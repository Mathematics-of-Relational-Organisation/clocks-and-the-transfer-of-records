# Lean sources for Volume VI

This package contains 48 local modules. The [package manifest](../DEPENDENCIES.json) identifies each prerequisite by version and checksum. Build the full route with `make lean` at the manuscript root. The [proof guide](../proofs/README.md) explains the scope of the formal evidence.

The [module inventory](../proofs/modules.tsv) lists source locations across the route. A shared module lives in the earliest package required by all its users. Package location alone does not specify which book states a theorem. Use the [selected statements](../proofs/Statements.md) to match a declaration to its mathematical use.

| Local source | Selected declarations here |
|---|---:|
| [Applications.Conditions](Applications/Conditions.lean) | 7 |
| [Applications.Delivery](Applications/Delivery.lean) | 22 |
| [Applications.InternalCalibration](Applications/InternalCalibration.lean) | 39 |
| [Applications.NativeContacts](Applications/NativeContacts.lean) | 13 |
| [Applications.Routes.Calibration](Applications/Routes/Calibration.lean) | 9 |
| [Applications.Routes.Catalogue](Applications/Routes/Catalogue.lean) | 6 |
| [Applications.Routes.Common](Applications/Routes/Common.lean) | 12 |
| [Applications.Routes.GroupReading](Applications/Routes/GroupReading.lean) | 4 |
| [Applications.Routes.History](Applications/Routes/History.lean) | 29 |
| [Applications.Routes.Information](Applications/Routes/Information.lean) | 9 |
| [Applications.Routes.LocalLimit](Applications/Routes/LocalLimit.lean) | 8 |
| [Applications.Routes.Necessity](Applications/Routes/Necessity.lean) | 5 |
| [Applications.Routes.Obstruction](Applications/Routes/Obstruction.lean) | 3 |
| [Applications.Routes.Pooling](Applications/Routes/Pooling.lean) | 10 |
| [Applications.Routes.Receiving](Applications/Routes/Receiving.lean) | 15 |
| [Applications.Routes.RelayLevels](Applications/Routes/RelayLevels.lean) | 11 |
| [Applications.Routes.RelaySignal](Applications/Routes/RelaySignal.lean) | 6 |
| [Applications.Routes.Reset](Applications/Routes/Reset.lean) | 4 |
| [Applications.Routes.Resonance](Applications/Routes/Resonance.lean) | 6 |
| [Applications.Routes.ResponseLoss](Applications/Routes/ResponseLoss.lean) | 22 |
| [Applications.Routes.Selection](Applications/Routes/Selection.lean) | 11 |
| [Applications.Routes.SharedReference](Applications/Routes/SharedReference.lean) | 12 |
| [Applications.Routes.Thirteen](Applications/Routes/Thirteen.lean) | 9 |
| [Applications.Routes.Witness](Applications/Routes/Witness.lean) | 10 |
| [Bound](relay/Bound.lean) | 5 |
| [Budget](relay/Budget.lean) | 3 |
| [Completion](relay/Completion.lean) | 4 |
| [Current](relay/Current.lean) | 4 |
| [Evidence](relay/Evidence.lean) | 5 |
| [Handoff](relay/Handoff.lean) | 5 |
| [LocalCue](relay/LocalCue.lean) | 2 |
| [MemorySize](relay/MemorySize.lean) | 2 |
| [Modes](relay/Modes.lean) | 5 |
| [MroClocks.ConditionalClock](MroClocks/ConditionalClock.lean) | 3 |
| [MroClocks.ControllerWindow](MroClocks/ControllerWindow.lean) | 3 |
| [MroClocks.OperationalIdentification](MroClocks/OperationalIdentification.lean) | 4 |
| [MroClocks.Receiver](MroClocks/Receiver.lean) | 6 |
| [MroClocks.RecordCapacity](MroClocks/RecordCapacity.lean) | 3 |
| [MroClocks.RelationalClockSelection](MroClocks/RelationalClockSelection.lean) | 4 |
| [MroClocks.RelationalPrediction](MroClocks/RelationalPrediction.lean) | 8 |
| [MroClocks.SignalTiming](MroClocks/SignalTiming.lean) | 3 |
| [Native](relay/Native.lean) | 7 |
| [Orbit](relay/Orbit.lean) | 10 |
| [Passage](relay/Passage.lean) | 6 |
| [Readings](relay/Readings.lean) | 10 |
| [Reflection](relay/Reflection.lean) | 5 |
| [Sharp](relay/Sharp.lean) | 7 |
| [Ternary](relay/Ternary.lean) | 4 |
