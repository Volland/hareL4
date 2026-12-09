## ADDED Requirements

### Requirement: Traced Interpreter
`Harel.Core.Interp` SHALL define `startT` and `macrostepT`, which run like `start` and `macrostep` and also return each microstep's consumed event and the transitions it took, and the package SHALL prove that forgetting the trace gives the plain interpreter's result.

Theorem: `Harel.Core.Interp.startT_plain`
Theorem: `Harel.Core.Interp.macrostepT_plain`

#### Scenario: Same result
- **WHEN** `macrostepT` and `macrostep` run with the same fuel, variant, chart, snapshot and event
- **THEN** they reach the same snapshot and effects
