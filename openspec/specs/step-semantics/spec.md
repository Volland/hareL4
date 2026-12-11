# step-semantics Specification

## Purpose
Defines the SCXML execution semantics of a single chart session twice, as a declarative relational specification that formalises the W3C prose and as an executable interpreter that follows W3C Appendix D, and proves that the interpreter is sound and complete for the specification and that the specification has the structural properties a statechart must have.

## Requirements

### Requirement: Effect-Pure Session
The core semantics SHALL describe one chart session and perform no effects. A step SHALL take a snapshot (`Fin n` configuration and history, datamodel store, internal queue, active invocations, known send ids, send and invoke id counters, session id, and top-level termination status with optional `donedata`) plus one external event, and return the next snapshot and ordered effects (`send`, `cancel`, `invoke` at macrostep end, `uninvoke`, `log`).

#### Scenario: Delayed send is an effect
- **WHEN** a transition executes `<send event="t" delay="5s" id="x"/>`
- **THEN** the step returns a `send` effect with delay 5 seconds and identifier `x`, and the snapshot holds no timer

#### Scenario: Delay with no whole part
- **WHEN** a `<send>` has `delay=".5s"`
- **THEN** its delay is 500 milliseconds

### Requirement: Relational Specification
`Harel.Core.Spec` SHALL define inductive relations `Start`, `Microstep` and `Macrostep` over snapshots, parameterised by `Variant`, formalising W3C SCXML 1.0 prose: ordered candidate guard evaluation (threading the store and queueing `error.execution`), the declarative DAG-kernel optimal transition set over enabled transitions, exit/entry order, history, `done.state` events, top-level final termination, and internal queue priority.

#### Scenario: Optimal set is declarative
- **WHEN** the definition of the optimal enabled transition set is read
- **THEN** it is stated as a property of the set (every member enabled, pairwise non-conflicting, and every omitted enabled transition preempted by some member under the variant's priority), not as an algorithm

### Requirement: Variant
`Harel.Core` SHALL define a `Variant`: a selection policy (a priority order on conflicting transitions) and one flag per recorded erratum, with laws (the priority is a strict total order). It SHALL provide `Variant.prose` (descendant-first, then document order) and `Variant.appendixD`. Structural theorems hold for every lawful variant unless stated otherwise.

#### Scenario: Variant fields
- **WHEN** the `Variant` structure is inspected
- **THEN** it holds the selection policy and one Boolean per erratum in `Harel.Core.Errata`

### Requirement: Shipped Variants Lawful
The package SHALL prove that `Variant.prose` and `Variant.appendixD` satisfy the variant laws.

Theorem: `Harel.Core.Variant.prose_lawful`
Theorem: `Harel.Core.Variant.appendixD_lawful`

#### Scenario: Two shipped variants
- **WHEN** `Variant.prose` and `Variant.appendixD` are inspected
- **THEN** both satisfy the variant laws and differ exactly in the flags listed in `Harel.Core.Errata`

### Requirement: Errata Are Checked Artefacts
Each point where W3C prose and Appendix D disagree SHALL be a constructor of `Erratum` with a counterexample chart in `Harel.Core.Errata`, and the package SHALL prove that toggling that single flag on `Variant.prose` changes a macrostep. The errata are `nestedParallelDone` and `transitionOrder`. Ambiguous prose readings SHALL be fixed by the IRP suite and vertep differential.

Theorem: `Harel.Core.Errata.variants_differ`

#### Scenario: Erratum without counterexample
- **WHEN** a flag is added to `Variant` with no counterexample chart
- **THEN** `Harel.Core.Errata.variants_differ` no longer covers every flag and the build fails

### Requirement: Executable Interpreter
`Harel.Core.Interp` SHALL define executable `start`, `microstep` and `macrostep` following W3C Appendix D, parameterised by `Variant`. `start` and `macrostep` SHALL take step fuel, where each eventless microstep, internal event and extra invocation round costs one unit, and return `outOfFuel` when stabilisation does not finish within it.

#### Scenario: Out of fuel
- **WHEN** a chart has an eventless transition cycle and `macrostep` runs with fuel 10
- **THEN** it returns `outOfFuel`

### Requirement: Interpreter Soundness
The package SHALL prove that every result the interpreter returns is related by the specification.

Theorem: `Harel.Core.Interp.start_sound`
Theorem: `Harel.Core.Interp.microstep_sound`
Theorem: `Harel.Core.Interp.macrostep_sound`

#### Scenario: Soundness
- **WHEN** `macrostep fuel v c s e` returns `ok s' effs`
- **THEN** `Macrostep v c s e s' effs` holds

### Requirement: Interpreter Completeness
The package SHALL prove that any `Start` or `Macrostep` derivation taking `n` steps, as `StartN` and `MacrostepN` count them, is returned by the interpreter when supplied fuel of at least `n`, and that any `Microstep` derivation is the interpreter's microstep.

Theorem: `Harel.Core.Interp.start_complete`
Theorem: `Harel.Core.Interp.microstep_complete`
Theorem: `Harel.Core.Interp.macrostep_complete`

#### Scenario: Completeness
- **WHEN** `Macrostep v c s e s' effs` holds with `n` steps and `fuel ≥ n`
- **THEN** `macrostep fuel v c s e` returns `ok s' effs`

### Requirement: Determinism
The package SHALL prove that the specification is deterministic: for a well-formed chart, equal snapshots and equal external events, `Start` and `Macrostep` each relate to at most one next snapshot and effect list.

Theorem: `Harel.Core.Spec.macrostep_deterministic`
Theorem: `Harel.Core.Spec.start_deterministic`

#### Scenario: Effects included
- **WHEN** `Macrostep v c s e s₁ f₁` and `Macrostep v c s e s₂ f₂` hold
- **THEN** `s₁ = s₂` and `f₁ = f₂`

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

### Requirement: Transition Selection
The package SHALL prove that the transition set the interpreter selects in each microstep is enabled, conflict-free and optimal under the variant's selection policy.

Theorem: `Harel.Core.Interp.select_enabled`
Theorem: `Harel.Core.Interp.select_conflictFree`
Theorem: `Harel.Core.Interp.select_optimal`

#### Scenario: Conflict-free set
- **WHEN** two transitions are selected in one microstep
- **THEN** their exit sets do not intersect

#### Scenario: Priority respected
- **WHEN** an enabled transition was omitted
- **THEN** a selected transition preempts it under the variant's priority order

### Requirement: Enabled Events
`Harel.Core` SHALL define `candidateEvents` (descriptors of active transitions), `enabledEvents (payloads : List D.Val)` and `enabledEventsExact (payload : D.Val)`, the candidates that fire as event names. The package SHALL prove `candidateEvents` matches every firing event and the other two characterise firing.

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

### Requirement: Traced Interpreter
`Harel.Core.Interp` SHALL define `startT` and `macrostepT`, which run like `start` and `macrostep` and also return each microstep's consumed event and the transitions it took, and the package SHALL prove that forgetting the trace gives the plain interpreter's result.

Theorem: `Harel.Core.Interp.startT_plain`
Theorem: `Harel.Core.Interp.macrostepT_plain`

#### Scenario: Same result
- **WHEN** `macrostepT` and `macrostep` run with the same fuel, variant, chart, snapshot and event
- **THEN** they reach the same snapshot and effects

### Requirement: Generated Identifiers
A `<send>` without `id` SHALL get the id `<sessionid>.send.<n>` (`send.<n>` for an empty session id), and an `<invoke>` without `id` the id `<state>.<n>`, from separate counters numbered from 1. The id SHALL be generated, and stored at `idlocation`, before anything else of the element is evaluated. A send's events SHALL carry the id as `sendid` only when the author gave `id` or `idlocation`.

#### Scenario: Generated send ids
- **WHEN** a session with an empty session id runs `<send event="t" idlocation="v"/>`
- **THEN** `send.1` is assigned to `v` before any other request of the send

#### Scenario: Author-named id is the sendid
- **WHEN** one transition sends `t` with no id, `u` with `id="x"`, then `v` with no id
- **THEN** the send effects have ids `send.1`, `x` and `send.2`, and only `x` is exposed as `sendid`

### Requirement: SCXML Event I/O Processor
The core SHALL support only the SCXML event I/O processor: a `<send>` whose type is neither absent, `http://www.w3.org/TR/scxml/#SCXMLEventProcessor` nor `scxml`, or whose target neither starts with `#_` nor is a URI, SHALL emit no effect and raise `error.execution` (W3C SCXML 6.2.4).

#### Scenario: Unsupported send type
- **WHEN** a transition sends with `type="http://example.org/other"`
- **THEN** no send effect is returned and `error.execution` is raised

#### Scenario: Unsupported target
- **WHEN** a transition sends to the target `nowhere`
- **THEN** no send effect is returned and `error.execution` is raised

### Requirement: Platform Events
`done.state.<id>` and `error.execution` events SHALL have type `platform`. `error.execution` SHALL carry the data `{kind: "execution", message}`, where a failure of the core itself has the message `execution error`, and an error inside a `<send>` SHALL carry the send's id as `sendid`.

#### Scenario: done.state is a platform event
- **WHEN** a compound state's final child is entered
- **THEN** `done.state.<id>` is bound with type `platform`

#### Scenario: Failing send names its id
- **WHEN** a `<send>` with `idlocation` fails after its id is generated
- **THEN** `error.execution` carries that id as `sendid` and the data `{kind: "execution", message: "execution error"}`

### Requirement: Finished Invocations
When the core binds `done.invoke.<id>` from an active invocation, it SHALL remove that invocation, so leaving its state later cancels nothing, and SHALL not forward that event to it under `autoforward`.

#### Scenario: Done invocation is not cancelled
- **WHEN** an invocation's `done.invoke.<id>` is processed and its state is then exited
- **THEN** no `uninvoke` effect is returned for it

#### Scenario: Finished invocation is not forwarded to
- **WHEN** an `autoforward` invocation receives `ping`, then its own `done.invoke.<id>`
- **THEN** only `ping` is forwarded to it

### Requirement: Assign From Children
`<assign>` SHALL take its value from `expr`, or else from its children: their text, or their markup when one is an element, evaluated through the datamodel's text content operation.

#### Scenario: Assign text and markup
- **WHEN** `<assign location="v">123</assign>` and an `<assign>` holding an inline `<scxml>` run
- **THEN** the datamodel evaluates `123` and the markup's text, and assigns each result

### Requirement: Inline Child Documents
An `invoke` effect SHALL carry its content separately from its params. Inline markup SHALL be passed on as its text, unevaluated, so the system layer can start the child document; inline content that is a lone text node SHALL be passed on as that text, unescaped and with its whitespace; other content SHALL be evaluated.

#### Scenario: Inline child document is invoke content
- **WHEN** a state with `<invoke><content><scxml version="1.0"><final id="f"/></scxml></content></invoke>` is entered
- **THEN** the `invoke` effect's content is that document's text and no datamodel request is made

#### Scenario: Inline text is passed on raw
- **WHEN** an `<invoke>` has inline content that is the single text node ` a < b `
- **THEN** the `invoke` effect's content is ` a < b `, with its whitespace and without escaping, and no datamodel request is made

### Requirement: Unreachable Targets In A System
A session SHALL carry the `<send>` targets its system reaches (`none` outside a system). In a system, a `<send>` to a target other than those, `#_internal`, the session's own `#_scxml_` address or an active invocation's `#_<invokeid>` SHALL emit no effect and raise `error.communication` on the internal queue (W3C SCXML 6.2.4).

#### Scenario: Unreachable target in a system
- **WHEN** a session of a system sends to `#_scxml_foo`, which its system does not reach
- **THEN** no send effect is returned and `error.communication` is raised

#### Scenario: Outside a system
- **WHEN** a session started without a system sends to `#_scxml_foo`
- **THEN** a send effect is returned

### Requirement: Legal Sessions In A System
The package SHALL prove that a start from any fresh snapshot reaches a legal configuration, and that a macrostep from a legal configuration reaches a legal configuration.

Theorem: `Harel.Core.Spec.startFrom_legal`
Theorem: `Harel.Core.Spec.macrostep_legal`

#### Scenario: Child session start
- **WHEN** a session starts with a store and session id the system chose
- **THEN** its configuration is legal

### Requirement: Macrostep Invariants
`Harel.Core` SHALL define the obligations under which a chart keeps an invariant of the store, internal queue and effects, one for each piece of executable content a macrostep can run. The package SHALL prove that a chart meeting them keeps the invariant across every macrostep on an admitted event, specified or computed.

Theorem: `Harel.Core.Spec.macrostep_preserves`
Theorem: `Harel.Core.Spec.macrostep_preserves_interp`

#### Scenario: Transition bodies
- **WHEN** a transition body is the piece being checked
- **THEN** its obligation assumes only events the transition matches

#### Scenario: Datamodel invariant
- **WHEN** a datamodel proves the obligations for its own invariant
- **THEN** that invariant holds after every macrostep, without a new induction over the step relation

### Requirement: Invoke Evaluation Order
Starting an `<invoke>` SHALL first take its id; if storing it at `idlocation` fails, it SHALL raise `error.execution` and stop. It SHALL then evaluate `type`, `src`, the content and the payload in that order, each even when an earlier one failed, the payload stopping at its first failing item. If any failed, it SHALL raise one `error.execution` and start no invocation.

#### Scenario: Failing type still evaluates the rest
- **WHEN** a state with `<invoke typeexpr="bad" srcexpr="s" namelist="x"/>` is entered and `bad` errors
- **THEN** `s` and `x` are still requested, one `error.execution` is queued and no `invoke` effect is returned

#### Scenario: Failing idlocation stops the invoke
- **WHEN** an `<invoke idlocation="l" typeexpr="t"/>` is started and the assignment to `l` errors
- **THEN** `error.execution` is queued and `t` is not requested

### Requirement: Invoke Error Message
The `error.execution` of a failed `<invoke>` SHALL carry the error of the most recent datamodel call when that call failed, and the generic `execution error` when a later call succeeded.

#### Scenario: Later call succeeds
- **WHEN** an `<invoke typeexpr="bad" srcexpr="s" namelist="x"/>` is entered, `bad` errors and `s` and `x` succeed
- **THEN** the queued `error.execution` carries the generic message

#### Scenario: Last failing call gives the message
- **WHEN** an `<invoke typeexpr="bad" namelist="x"/>` is entered, `bad` errors and then reading `x` errors
- **THEN** the queued `error.execution` carries the error of `x`

### Requirement: Budgeted Macrostep
`Harel.Core.Interp` SHALL define `startB` and `macrostepB`, which run like `startT` and `macrostepT` under a microstep budget `B`. Each microstep that takes transitions and each internal event SHALL be charged. When a charge would exceed `B`, the run SHALL stop and report the budget exhausted, with the microsteps taken, the snapshot and the effects so far.

#### Scenario: Partial macrostep
- **WHEN** an event enters a cycle of eventless transitions and `macrostepB` runs with budget 3
- **THEN** it reports the budget exhausted, with the event's microstep and the two eventless microsteps after it recorded, and the snapshot after them

### Requirement: Budget Agreement
The package SHALL prove that a budgeted run that does not exhaust its budget gives the traced run's result, and that a traced run whose charges fit in the budget is not exhausted by it.

Theorem: `Harel.Core.Interp.macrostepB_within`
Theorem: `Harel.Core.Interp.macrostepB_enough`
Theorem: `Harel.Core.Interp.startB_within`
Theorem: `Harel.Core.Interp.startB_enough`

#### Scenario: Within the budget
- **WHEN** `macrostepT` finishes a macrostep with charges at most `B`
- **THEN** `macrostepB` with budget `B` returns the same snapshot, effects and microsteps, not exhausted

### Requirement: Session Cancellation
`Harel.Core.Interp.cancel` SHALL exit a running session's configuration in exit order, running `onexit` and returning `uninvoke` for active invocations. It SHALL then evaluate the `donedata` of an active top-level final state, clear the internal queue and mark the session done. A session that is not running SHALL be returned unchanged.

#### Scenario: Cancel exits every state
- **WHEN** a session in `p` with an active invocation in child `c` is cancelled
- **THEN** `c`'s and then `p`'s `onexit` run, the invocation's `uninvoke` effect is returned and the session is done

#### Scenario: Cancel of a finished session
- **WHEN** a session that is already done is cancelled
- **THEN** its snapshot is unchanged and no effect is returned

### Requirement: Cancellation Specified
`Harel.Core.Spec.Cancel` SHALL relate a snapshot to the snapshot and effects of cancelling it, and the package SHALL prove `Harel.Core.Interp.cancel` sound and complete for it and the relation deterministic.

Theorem: `Harel.Core.Interp.cancel_sound`
Theorem: `Harel.Core.Interp.cancel_complete`
Theorem: `Harel.Core.Spec.cancel_deterministic`

#### Scenario: Interpreter and rule agree
- **WHEN** `cancel` returns a snapshot and effects for a snapshot
- **THEN** `Spec.Cancel` relates them, and no other result is related
