## MODIFIED Requirements

### Requirement: Datamodel Interface
`Harel.Core` SHALL define `Datamodel` supplying expression, location, value and store types plus pure, total `Store`-threading operations (`Store → ... → Except DmError α × Store`, a failing operation also returning its store) for conditions, expressions, assignments, `<data>` initialisation, `_event` binding, `foreach` iteration and item binding, and `namelist` names, with a `ReadOnlyCond` law and the `DmCodec` / `LawfulDmCodec` text codec.

#### Scenario: Pure evaluation
- **WHEN** a condition is evaluated twice on equal stores and equal events
- **THEN** both evaluations return equal results

#### Scenario: Failing operation keeps its store
- **WHEN** a datamodel operation fails after changing its store
- **THEN** the core continues from the changed store and places `error.execution` on the internal queue

### Requirement: Tape Datamodel
`Harel.Tape` SHALL provide, for each datamodel language `lang`, a datamodel `Tape lang` whose expressions and locations are their source strings (`LawfulDmCodec (Tape lang)`) and whose answers come from a recorded tape naming each expected request. A matching entry is consumed, an `Error` answer included; a missing or mismatched entry latches a fault in the store, which replay reports as an error, never as SCXML `error.execution`.

#### Scenario: Answers consumed in order
- **WHEN** a step requests a condition, then an assignment, with a tape holding those answers
- **THEN** the step consumes them in order

#### Scenario: Tape mismatch
- **WHEN** the step requests a condition and the next tape answer is for an assignment
- **THEN** the step fails with a tape mismatch naming both operations
