## ADDED Requirements

### Requirement: Invoke Params Override Data
A Native session started by `<invoke>` SHALL give each `<data>` item named by the invoke's `namelist` or `<param>` the passed value instead of its own initial value (W3C SCXML 6.4.4).

#### Scenario: Param overrides data
- **WHEN** a parent invokes a child with `<param name="Var1" expr="5"/>` and the child declares `<data id="Var1" expr="0"/>`
- **THEN** `Var1` is 5 in the child
