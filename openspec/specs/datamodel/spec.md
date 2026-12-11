# datamodel Specification

## Purpose
Defines the datamodel interface the core semantics is generic over, and the Null and Tape datamodels; the Native datamodel has its own spec.

## Requirements

### Requirement: Datamodel Interface
`Harel.Core` SHALL define `Datamodel` supplying expression, location, value and store types plus pure, total `Store`-threading operations (`Store → ... → Except DmError α × Store`, a failing operation also returning its store) for conditions, expressions, assignments, `<data>` initialisation, `_event` binding, `foreach` iteration and item binding, `namelist` names and text content, with a `ReadOnlyCond` law and the `DmCodec` / `LawfulDmCodec` text codec.

#### Scenario: Pure evaluation
- **WHEN** a condition is evaluated twice on equal stores and equal events
- **THEN** both evaluations return equal results

#### Scenario: Failing operation keeps its store
- **WHEN** a datamodel operation fails after changing its store
- **THEN** the core continues from the changed store and places `error.execution` on the internal queue

#### Scenario: Markup content is text
- **WHEN** a `<send>` or `<data>` holds markup in no namespace
- **THEN** the datamodel is asked to evaluate its text, which declares `xmlns=""` where the namespace changes

### Requirement: Errors Become Events
When a datamodel operation returns an error, the semantics SHALL abandon the rest of the current executable content block and place `error.execution` on the internal queue (W3C SCXML 5.10, 4.9). A condition that errors SHALL be false and raise it. `<data>` items SHALL be declared unbound first and then given their initial values in document order; a value that errors SHALL leave its item unbound and raise it.

#### Scenario: Failing guard
- **WHEN** a transition's condition returns an error
- **THEN** the transition is not enabled and `error.execution` is placed on the internal queue

#### Scenario: Failing assignment
- **WHEN** the second of three actions in an `onentry` returns an error
- **THEN** the third action is not executed and `error.execution` is placed on the internal queue

#### Scenario: Data declared before values
- **WHEN** an early-binding chart declares `a` with `expr="1"`, `b` with no value and `c` with text content
- **THEN** `a`, `b` and `c` are declared unbound, then `a` gets `1` and `c` the value of its text

#### Scenario: Late binding sets only given values
- **WHEN** a late-binding chart enters, for the first time, a state whose `<data>` item has no `expr` and no content
- **THEN** the item stays as it was declared at start, and no datamodel request is issued for it

### Requirement: In Predicate Is Native
The `In(stateId)` predicate SHALL be evaluated by the core semantics against the current configuration for every datamodel, never by the datamodel.

#### Scenario: In with Tape
- **WHEN** a condition of the Tape datamodel is `In('s1')`
- **THEN** the core answers it and no tape entry is consumed

### Requirement: Null Datamodel
`Harel.Core` SHALL provide the SCXML `null` datamodel, whose only condition is `In()` and which has no store, so a chart over it runs with no oracle. Its codec writes conditions as `In('id')` and is lawful (`LawfulDmCodec Null`).

#### Scenario: Null chart runs natively
- **WHEN** a chart with `datamodel="null"` is stepped
- **THEN** it runs with no external input other than events

### Requirement: Tape Datamodel
`Harel.Tape` SHALL provide, for each datamodel language `lang`, a datamodel `Tape lang` whose expressions and locations are their source strings (`LawfulDmCodec (Tape lang)`) and whose answers come from a recorded tape naming each expected request. A matching entry is consumed, an `Error` answer included; a missing or mismatched entry latches a fault in the store, which replay reports as an error, never as SCXML `error.execution`.

#### Scenario: Answers consumed in order
- **WHEN** a step requests a condition, then an assignment, with a tape holding those answers
- **THEN** the step consumes them in order

#### Scenario: Tape mismatch
- **WHEN** the step requests a condition and the next tape answer is for an assignment
- **THEN** the step fails with a tape mismatch naming both operations

### Requirement: Tape Event Data
The Tape datamodel SHALL request an event whose data is `undefined` as an event without data, the way vertep writes no data.

#### Scenario: Undefined event data is no data
- **WHEN** a `done.state` event carries data that evaluated to `undefined`
- **THEN** the tape entry for it is the event without data

### Requirement: Tape Replay Determinism
The package SHALL prove that a step under the Tape datamodel is a function of the snapshot, the event and the tape.

Theorem: `Harel.Tape.step_deterministic`

#### Scenario: Equal tapes
- **WHEN** a chart is stepped twice from equal snapshots with equal events and equal tapes
- **THEN** the results are equal
