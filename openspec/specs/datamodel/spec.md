# datamodel Specification

## Purpose
Defines the datamodel interface the core semantics is generic over, and the Null and Tape datamodels; the Native datamodel has its own spec.

## Requirements

### Requirement: Datamodel Interface
`Harel.Core` SHALL define a `Datamodel` structure that supplies an expression type, a location type, a value type, a store type, and pure, total operations to evaluate a condition, evaluate an expression, assign to a location, declare and initialise data items, bind `_event`, and iterate for `foreach`. Every operation SHALL return `Except DmError α` in a pure monad over the store, with no `IO`.

#### Scenario: Pure evaluation
- **WHEN** a condition is evaluated twice on equal stores and equal events
- **THEN** both evaluations return equal results

### Requirement: Errors Become Events
When a datamodel operation returns an error, the semantics SHALL abandon the rest of the current executable content block and place `error.execution` on the internal queue, as W3C SCXML 5.10 and 4.9 require. A condition that errors SHALL be treated as false and SHALL raise `error.execution`.

#### Scenario: Failing guard
- **WHEN** a transition's condition returns an error
- **THEN** the transition is not enabled and `error.execution` is placed on the internal queue

#### Scenario: Failing assignment
- **WHEN** the second of three actions in an `onentry` returns an error
- **THEN** the third action is not executed and `error.execution` is placed on the internal queue

### Requirement: In Predicate Is Native
The `In(stateId)` predicate SHALL be evaluated by the core semantics against the current configuration for every datamodel, never by the datamodel.

#### Scenario: In with Tape
- **WHEN** a condition of the Tape datamodel is `In('s1')`
- **THEN** the core answers it and no tape entry is consumed

### Requirement: Null Datamodel
`Harel.Core` SHALL provide the SCXML `null` datamodel, whose only condition is `In()` and which has no store, so a chart over it runs with no oracle.

#### Scenario: Null chart runs natively
- **WHEN** a chart with `datamodel="null"` is stepped
- **THEN** it runs with no external input other than events

### Requirement: Tape Datamodel
`Harel.Tape` SHALL provide a datamodel whose expressions are opaque strings and whose answers come from a tape of recorded answers, each naming the operation it answers. Evaluating an operation SHALL consume the next answer, and SHALL fail with a tape mismatch if the next answer is for a different operation.

#### Scenario: Answers consumed in order
- **WHEN** a step requests a condition, then an assignment, with a tape holding those two answers
- **THEN** the step consumes both in order

#### Scenario: Tape mismatch
- **WHEN** the step requests a condition and the next tape answer is for an assignment
- **THEN** the step fails with a tape mismatch naming both operations

### Requirement: Tape Replay Determinism
The package SHALL prove that a step under the Tape datamodel is a function of the snapshot, the event and the tape.

Theorem: `Harel.Tape.step_deterministic`

#### Scenario: Equal tapes
- **WHEN** a chart is stepped twice from equal snapshots with equal events and equal tapes
- **THEN** the results are equal
