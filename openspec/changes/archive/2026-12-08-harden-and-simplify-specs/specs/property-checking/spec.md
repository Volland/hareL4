# Spec Delta

## MODIFIED Requirements

### Requirement: Finite Charts
The checker SHALL accept a chart whose reachable state space is finite and whose macrosteps stabilize within finite fuel: a Null-datamodel chart, or a Native-datamodel chart whose data items all have finite types (Booleans, enumerations, bounded integers, nullable finite types, and records or fixed-length lists of these), including charts with data-bounded loops. Otherwise it SHALL refuse and name the unbounded item or diverging trace.

#### Scenario: Unbounded integer refused
- **WHEN** a chart has a data item of type `Int` without bounds
- **THEN** the checker refuses and names the data item

### Requirement: Certificates
Each certificate SHALL carry a microstep `fuel` bound (discharging termination and exact `Macrostep` closure together via `macrostep_sound` and `macrostep_deterministic`, with no dependency on `Harel.Termination`). For `always p`, `unreachable p`, `deadlockFree` and `neverDropped e S`, the checker SHALL emit an inductive invariant indexed into canonical `Fin n` buckets for sublinear kernel lookup; for `reachable p`, it SHALL emit a finite witness trace.

#### Scenario: Witness for reachability
- **WHEN** the checker proves `reachable (inState "review")`
- **THEN** its certificate holds the fuel bound, the event sequence `start`, `pay`, `authorized` and the snapshots after each
