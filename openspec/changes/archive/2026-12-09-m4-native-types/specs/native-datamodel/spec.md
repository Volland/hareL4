## ADDED Requirements

### Requirement: Fault Classification
Every error the Native evaluator returns SHALL be a type fault or a value fault:
- **Type fault:** a value of the wrong type, a non-Boolean condition, or an assignment to a read-only location. Its message starts with `type error: `.
- **Value fault:** division by zero, an index out of range, or a data item not declared yet. With late binding, a data item is undeclared until its state is entered.

#### Scenario: Undeclared item
- **WHEN** an expression reads a data item that is not declared
- **THEN** evaluation fails with a value fault, whose message does not start with `type error: `

## MODIFIED Requirements

### Requirement: Static Type System
`Harel.Native` SHALL define static types: never, null, Boolean, integer, string, list, record, nullable `τ?` (admitting `null` or `τ`) and the dynamic type `any`. It SHALL also define:
- typing judgements for expressions, locations, conditions and executable content;
- type declarations for `<data>` items;
- the typing judgement of a chart (`ChartOk`) and a decidable checker.

It SHALL prove that the checker decides the judgement.

Theorem: `Harel.Native.Typing.check_iff`

#### Scenario: Ill-typed assignment
- **WHEN** a data item declared `Int` is assigned a string expression
- **THEN** the checker rejects the chart

### Requirement: Typed Event Payloads
A chart SHALL be able to declare an event signature mapping an event descriptor to a payload type, such as `pay : {amount : Int}`. An event conforms when its payload has the type of every declared descriptor matching its name. The checker SHALL type `_event.data` in a transition by the joined signatures of its descriptors, and SHALL check that every event the chart or the platform raises or sends conforms.

#### Scenario: Platform events
- **WHEN** a chart declares a signature for `error.execution` that does not admit `{kind, message}`
- **THEN** the checker rejects the chart

#### Scenario: Payload field typed
- **WHEN** a transition on `pay` reads `_event.data.amount` and `pay : {amount : Int}` is declared
- **THEN** the field has type `Int` in the condition

#### Scenario: Wrong payload sent
- **WHEN** a chart sends `pay` with payload `{amount := "ten"}`
- **THEN** the checker rejects the chart

### Requirement: Type Soundness
A session is typed when its declared data items hold values of their types, `_event` is `null` or an event, and its queue and effects carry only conforming events, none an `error.execution` caused by a type fault. The package SHALL prove that a macrostep of a well-typed chart, from a typed session on a conforming event, leaves a typed session.

Theorem: `Harel.Native.Typing.macrostep_sound`
Theorem: `Harel.Native.Typing.store_preserved`
Theorem: `Harel.Native.Typing.events_conform`

#### Scenario: No type errors at run time
- **WHEN** a well-typed chart takes a macrostep on a conforming event
- **THEN** no `error.execution` in it is caused by a type fault, the store matches the declared types, and every queued, sent or forwarded event conforms

### Requirement: vertep Typed Step Hook
The type soundness theorem SHALL be stated in the shape of vertep-lean's `TypedStepSoundness`: a typed session and a conforming input, with a step that succeeds, give a typed session. It SHALL be stated for the interpreter's macrostep too, so that the hook can be filled from it when vertep-lean is rebased onto hareL4.

Theorem: `Harel.Native.Typing.macrostep_sound_interp`

#### Scenario: Hook filled
- **WHEN** vertep-lean is rebased onto hareL4
- **THEN** its `TypedStepSoundness` instance for typed charts is a corollary of `Harel.Native.Typing.macrostep_sound_interp`
