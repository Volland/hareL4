## MODIFIED Requirements

### Requirement: Datamodel Interface
`Harel.Core` SHALL define `Datamodel` supplying expression, location, value and store types plus pure, total `Store`-threading operations (`Store → ... → Except DmError (α × Store)`) for conditions, expressions, assignments, `<data>` initialisation, `_event` binding, `foreach` iteration and item binding, and `namelist` names, with a `ReadOnlyCond` law and the `DmCodec` / `LawfulDmCodec` text codec.

#### Scenario: Pure evaluation
- **WHEN** a condition is evaluated twice on equal stores and equal events
- **THEN** both evaluations return equal results

### Requirement: Errors Become Events
When a datamodel operation returns an error, the semantics SHALL abandon the rest of the current executable content block and place `error.execution` on the internal queue (W3C SCXML 5.10, 4.9). A condition that errors SHALL be false and raise `error.execution`; a `<data>` initialisation that errors SHALL leave the item declared without a value and raise it.

#### Scenario: Failing guard
- **WHEN** a transition's condition returns an error
- **THEN** the transition is not enabled and `error.execution` is placed on the internal queue

#### Scenario: Failing assignment
- **WHEN** the second of three actions in an `onentry` returns an error
- **THEN** the third action is not executed and `error.execution` is placed on the internal queue
