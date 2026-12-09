## MODIFIED Requirements

### Requirement: Datamodel Interface
`Harel.Core` SHALL define `Datamodel` supplying expression, location, value and store types plus pure, total `Store`-threading operations (`Store → ... → Except DmError α × Store`, a failing operation also returning its store) for conditions, expressions, assignments, `<data>` initialisation, `_event` binding, `foreach` iteration and item binding, `namelist` names and text content, with a `ReadOnlyCond` law and the `DmCodec` / `LawfulDmCodec` text codec.

#### Scenario: Pure evaluation
- **WHEN** a condition is evaluated twice on equal stores and equal events
- **THEN** both evaluations return equal results

#### Scenario: Failing operation keeps its store
- **WHEN** a datamodel operation fails after changing its store
- **THEN** the core continues from the changed store and places `error.execution` on the internal queue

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
