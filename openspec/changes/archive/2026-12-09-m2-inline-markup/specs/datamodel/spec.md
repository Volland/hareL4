## MODIFIED Requirements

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
