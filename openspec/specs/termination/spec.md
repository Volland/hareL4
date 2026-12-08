# termination Specification

## Purpose
Gives a decidable, proven sufficient condition under which every macrostep of a chart terminates, so callers of certified charts need no fuel reasoning.

## Requirements

### Requirement: Termination Certificate
`Harel.Termination` SHALL define a decidable check `certify : WFChart D → Option TermCert` over the chart's eventless-transition and `<raise>` graph, and SHALL prove that a certificate gives a bound on the number of microsteps of every macrostep from every reachable snapshot. The first version SHALL at least certify charts whose graph of eventless transitions and raised internal events is acyclic.

Theorem: `Harel.Termination.certify_sound`

#### Scenario: Acyclic chart certified
- **WHEN** the graph whose edges are eventless transitions and edges from a `<raise>` to the transitions that handle the raised event has no cycle
- **THEN** `certify` returns a certificate

#### Scenario: Bound used
- **WHEN** a chart has a certificate with bound `b`
- **THEN** `macrostep b` never returns `outOfFuel` from a reachable snapshot

### Requirement: Total Macrostep For Certified Charts
`Harel.Termination` SHALL provide `macrostepTotal` for certified charts, with no fuel argument and no `outOfFuel` result, and SHALL prove it equal to the interpreter's `macrostep` at the certificate's bound.

Theorem: `Harel.Termination.macrostepTotal_eq`

#### Scenario: No fuel for the caller
- **WHEN** a caller has a `TermCert` for a chart
- **THEN** it steps the chart with `macrostepTotal` and receives a snapshot and effects
