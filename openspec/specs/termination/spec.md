# termination Specification

## Purpose
Gives a decidable, proven sufficient condition under which every macrostep of a chart terminates, so callers of certified charts need no fuel reasoning.

## Requirements

### Requirement: Termination Certificate
`Harel.Termination` SHALL define `certify : WFChart D → Option TermCert`. It ranks the events transition bodies queue, so that the events a handled event's transitions queue rank lower, and it allows `<foreach>`. The package SHALL prove that a certified chart's start, and every macrostep from any snapshot, finish within some fuel, and with any larger fuel.

Theorem: `Harel.Termination.certify_sound`

#### Scenario: Acyclic chart certified
- **WHEN** a chart has no eventless transition and its internal causal graph has no cycle through handled events
- **THEN** `certify` returns a certificate

#### Scenario: Bound used
- **WHEN** a chart has a certificate `cert`
- **THEN** for every snapshot `s` and event `e` there is a fuel from which `macrostep` never returns `outOfFuel`

#### Scenario: Unprovable chart refused
- **WHEN** a chart has an eventless transition, handles `error.execution`, `error.communication` or `done.state.*`, queues a handled event outside transition bodies, or queues an event whose name is unknown and that is not provably unhandled
- **THEN** `certify` returns `none`

### Requirement: Total Macrostep For Certified Charts
`Harel.Termination` SHALL provide fuel-free `startTotal` and `macrostepTotal` for charts with a checked certificate, on arbitrary `Snapshot D` values, without requiring a reachability proof from callers. It SHALL prove that they equal the interpreter's `start` and `macrostep` for every fuel from some bound on.

Theorem: `Harel.Termination.startTotal_eq`
Theorem: `Harel.Termination.macrostepTotal_eq`

#### Scenario: No fuel for the caller
- **WHEN** a caller has a checked `TermCert` for a chart
- **THEN** it starts and steps the chart with `startTotal` and `macrostepTotal` and receives a snapshot and effects
