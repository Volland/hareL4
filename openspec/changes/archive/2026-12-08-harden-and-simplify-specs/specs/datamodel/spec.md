# Spec Delta

## MODIFIED Requirements

### Requirement: Datamodel Interface
`Harel.Core` SHALL define `Datamodel` supplying expression, location, value and store types plus pure, total `Store`-threading operations (`Store → ... → Except DmError (α × Store)`) for conditions, expressions, assignments, `<data>` initialisation, `_event` binding and `foreach` iteration, with a `ReadOnlyCond` law for pure-guard instances and a `DmCodec` / `LawfulDmCodec` text codec interface for SCXML serialization.

#### Scenario: Pure evaluation
- **WHEN** a condition is evaluated twice on equal stores and equal events
- **THEN** both evaluations return equal results

### Requirement: Tape Datamodel
`Harel.Tape` SHALL provide a datamodel with string expressions (`LawfulDmCodec Tape`) whose answers come from a recorded tape naming each expected operation. Consuming a matching entry advances the tape in `Tape.Store`; a missing or mismatched entry latches a `TapeMismatch` fault in `Tape.Store` that `Harel.Tape` replay surfaces as an error so mismatches are never swallowed as SCXML `error.execution`.

#### Scenario: Answers consumed in order
- **WHEN** a step requests a condition, then an assignment, with a tape holding those two answers
- **THEN** the step consumes both in order

#### Scenario: Tape mismatch
- **WHEN** the step requests a condition and the next tape answer is for an assignment
- **THEN** the step fails with a tape mismatch naming both operations
