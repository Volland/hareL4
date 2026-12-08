# Spec Delta

## MODIFIED Requirements

### Requirement: Effect-Pure Session
The core semantics SHALL describe one chart session and perform no effects. A step SHALL take a snapshot (`Fin n` configuration and history, datamodel store, internal queue, active invocations, known send ids, monotonic id counter, and top-level termination status with optional `donedata`) plus one external event, and return the next snapshot and ordered effects (`send`, `cancel`, `invoke` at macrostep end, `uninvoke`, `log`).

#### Scenario: Delayed send is an effect
- **WHEN** a transition executes `<send event="t" delay="5s" id="x"/>`
- **THEN** the step returns a `send` effect with delay 5 seconds and identifier `x`, and the snapshot holds no timer

### Requirement: Relational Specification
`Harel.Core.Spec` SHALL define inductive relations `Start`, `Microstep` and `Macrostep` over snapshots, parameterised by `Variant`, formalising W3C SCXML 1.0 prose: ordered candidate guard evaluation (threading the store and queueing `error.execution`), the declarative DAG-kernel optimal transition set over enabled transitions, exit/entry order, history, `done.state` events, top-level final termination, and internal queue priority.

#### Scenario: Optimal set is declarative
- **WHEN** the definition of the optimal enabled transition set is read
- **THEN** it is stated as a property of the set (every member enabled, pairwise non-conflicting, and every omitted enabled transition preempted by some member under the variant's priority), not as an algorithm

### Requirement: Errata Are Checked Artefacts
Each point where W3C prose and Appendix D disagree SHALL be a constructor of `Erratum` in `Harel.Core.Errata` with a counterexample chart, and the package SHALL prove that toggling that single erratum flag on `Variant.prose` yields a different macrostep. Ambiguous prose readings SHALL be fixed by the IRP suite and vertep differential and documented beside the erratum.

Theorem: `Harel.Core.Errata.variants_differ`

#### Scenario: Erratum without counterexample
- **WHEN** a flag is added to `Variant` with no counterexample chart
- **THEN** `Harel.Core.Errata.variants_differ` no longer covers every flag and the build fails

### Requirement: Executable Interpreter
`Harel.Core.Interp` SHALL define executable `start`, `microstep` and `macrostep` following W3C Appendix D, parameterised by `Variant`, with both `start` and `macrostep` taking microstep fuel and returning `outOfFuel` when initial or event-driven stabilization does not finish within that bound.

#### Scenario: Out of fuel
- **WHEN** a chart has an eventless transition cycle and `macrostep` runs with fuel 10
- **THEN** it returns `outOfFuel`

### Requirement: Interpreter Completeness
The package SHALL prove that any `Start` or `Macrostep` derivation taking `n` microsteps (and any `Microstep` derivation) is returned by the interpreter when supplied fuel of at least `n`.

Theorem: `Harel.Core.Interp.start_complete`
Theorem: `Harel.Core.Interp.microstep_complete`
Theorem: `Harel.Core.Interp.macrostep_complete`

#### Scenario: Completeness
- **WHEN** `Macrostep v c s e s' effs` holds with `n` microsteps and `fuel ≥ n`
- **THEN** `macrostep fuel v c s e` returns `ok s' effs`

### Requirement: Determinism
The package SHALL prove that the specification is deterministic: for a well-formed chart, equal snapshots and equal external events, `Start` and `Macrostep` each relate to at most one next snapshot and effect list.

Theorem: `Harel.Core.Spec.macrostep_deterministic`
Theorem: `Harel.Core.Spec.start_deterministic`

#### Scenario: Effects included
- **WHEN** `Macrostep v c s e s₁ f₁` and `Macrostep v c s e s₂ f₂` hold
- **THEN** `s₁ = s₂` and `f₁ = f₂`

### Requirement: Enabled Events
`Harel.Core` SHALL define `candidateEvents` (descriptor-matched active transitions for any `D`), `enabledEvents (payloads : List D.Val)` (for read-only guards), and `enabledEventsExact (payload : D.Val)`. The package SHALL prove `candidateEvents` over-approximates firing events and the exact forms characterize firing on stable snapshots.

Theorem: `Harel.Core.Spec.candidateEvents_complete`
Theorem: `Harel.Core.Spec.enabledEvents_iff`
Theorem: `Harel.Core.Spec.enabledEventsExact_iff`

#### Scenario: Payload-dependent guard
- **WHEN** state `cart` has `<transition event="pay" cond="amount > 0">` and the candidate payload list contains `{amount := 10}`
- **THEN** `pay` is in `enabledEvents`, and with the exact payload `{amount := 0}` it is not in `enabledEventsExact`

### Requirement: No Undeclared Locations
The package SHALL prove that every `<data>` initialisation request a step issues names a `<data>` item declared by the chart (and under late binding, only on first entry to its owning state), while undeclared assignment locations in `<assign>` come from chart syntax and raise `error.execution` at run time.

Theorem: `Harel.Core.Spec.requests_declared`

#### Scenario: Assignment target
- **WHEN** a step issues a data-declaration request or executes an `<assign>`
- **THEN** declared `<data>` requests only name chart `<data>` items, and an undeclared `<assign>` target comes from chart syntax and raises `error.execution`
