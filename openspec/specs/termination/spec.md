# termination Specification

## Purpose
Gives a decidable, proven sufficient condition under which every macrostep of a chart terminates, so callers of certified charts need no fuel reasoning.

## Requirements

### Requirement: Termination Certificate
`Harel.Termination` SHALL define `certify : WFChart D → Option TermCert` over the full internal causal graph (eventless transitions, `<raise>`, undelayed `<send target="#_internal">`, `done.state.*`, and `error.*` or wildcard handlers), rejecting internal-event producers inside `<foreach>`. It SHALL prove that a certificate yields a microstep bound linear in `s.internalQueue.length` for `start` and `macrostep` on any snapshot.

Theorem: `Harel.Termination.certify_sound`

#### Scenario: Acyclic chart certified
- **WHEN** a chart has no internal-event producer inside `<foreach>` and its full internal causal graph has no cycle
- **THEN** `certify` returns a certificate

#### Scenario: Bound used
- **WHEN** a chart has a certificate `cert`
- **THEN** `macrostep (cert.bound s)` never returns `outOfFuel` from any snapshot `s`

### Requirement: Total Macrostep For Certified Charts
`Harel.Termination` SHALL provide fuel-free `startTotal` and `macrostepTotal` for certified charts on arbitrary `Snapshot D` values (without requiring a reachability proof from callers), and SHALL prove them equal to the interpreter's `start` and `macrostep` at the certificate's bound.

Theorem: `Harel.Termination.startTotal_eq`
Theorem: `Harel.Termination.macrostepTotal_eq`

#### Scenario: No fuel for the caller
- **WHEN** a caller has a `TermCert` for a chart
- **THEN** it starts and steps the chart with `startTotal` and `macrostepTotal` and receives a snapshot and effects
