## MODIFIED Requirements

### Requirement: Executable Interpreter
`Harel.Core.Interp` SHALL define executable `start`, `microstep` and `macrostep` following W3C Appendix D, parameterised by `Variant`. `start` and `macrostep` SHALL take step fuel, where each eventless microstep, internal event and extra invocation round costs one unit, and return `outOfFuel` when stabilisation does not finish within it.

#### Scenario: Out of fuel
- **WHEN** a chart has an eventless transition cycle and `macrostep` runs with fuel 10
- **THEN** it returns `outOfFuel`

### Requirement: Interpreter Completeness
The package SHALL prove that any `Start` or `Macrostep` derivation taking `n` steps, as `StartN` and `MacrostepN` count them, is returned by the interpreter when supplied fuel of at least `n`, and that any `Microstep` derivation is the interpreter's microstep.

Theorem: `Harel.Core.Interp.start_complete`
Theorem: `Harel.Core.Interp.microstep_complete`
Theorem: `Harel.Core.Interp.macrostep_complete`

#### Scenario: Completeness
- **WHEN** `Macrostep v c s e s' effs` holds with `n` steps and `fuel ≥ n`
- **THEN** `macrostep fuel v c s e` returns `ok s' effs`

### Requirement: Legal Configurations
The package SHALL prove that `Start` reaches a legal configuration and that `Microstep` preserves legality. A configuration is legal when it contains the root, every active non-atomic `<state>` has exactly one active child, every active parallel state has all its non-history children active, every active state's parent is active, and no history state is active.

Theorem: `Harel.Core.Spec.start_legal`
Theorem: `Harel.Core.Spec.microstep_legal`

#### Scenario: Compound exclusivity
- **WHEN** a microstep is taken from a legal configuration
- **THEN** no compound state has two active children afterwards

#### Scenario: Parallel completeness
- **WHEN** a parallel state is active after a microstep
- **THEN** all its regions are active

### Requirement: Errata Are Checked Artefacts
Each point where W3C prose and Appendix D disagree SHALL be a constructor of `Erratum` with a counterexample chart in `Harel.Core.Errata`, and the package SHALL prove that toggling that single flag on `Variant.prose` changes a macrostep. The errata are `nestedParallelDone` and `transitionOrder`. Ambiguous prose readings SHALL be fixed by the IRP suite and vertep differential.

Theorem: `Harel.Core.Errata.variants_differ`

#### Scenario: Erratum without counterexample
- **WHEN** a flag is added to `Variant` with no counterexample chart
- **THEN** `Harel.Core.Errata.variants_differ` no longer covers every flag and the build fails

### Requirement: Enabled Events
`Harel.Core` SHALL define `candidateEvents` (descriptors of active transitions), `enabledEvents (payloads : List D.Val)` and `enabledEventsExact (payload : D.Val)`, the candidates that fire as event names. The package SHALL prove `candidateEvents` matches every firing event and the other two characterise firing.

Theorem: `Harel.Core.Spec.candidateEvents_complete`
Theorem: `Harel.Core.Spec.enabledEvents_iff`
Theorem: `Harel.Core.Spec.enabledEventsExact_iff`

#### Scenario: Payload-dependent guard
- **WHEN** state `cart` has `<transition event="pay" cond="amount > 0">` and the candidate payload list contains `{amount := 10}`
- **THEN** `pay` is in `enabledEvents`, and with the exact payload `{amount := 0}` it is not in `enabledEventsExact`
