# property-checking Specification

## Purpose
Lets a user establish properties of their own chart as Lean theorems, by running a checker in compiled code that emits a certificate and checking the certificate in the kernel, with no axiom beyond the allowed three.

## Requirements

### Requirement: Property Language
`Harel.Check` SHALL define properties over the macrostep relation of a chart with a declared environment (a finite set of external events with finite payload domains): `always p` (an invariant), `reachable p`, `unreachable p`, `deadlockFree` (from every reachable stable snapshot some declared event fires a transition) and `neverDropped e S` (event `e` always fires a transition while state `S` is active), where `p` ranges over configurations, the data store and the last event.

#### Scenario: Unreachable state
- **WHEN** a user states `unreachable (inState "paid" ∧ total ≤ 0)` for the order chart
- **THEN** it is a `Prop` about the chart's reachable snapshots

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

### Requirement: Kernel-Checked Certificate Verifiers
`Harel.Check` SHALL provide certificate verifiers as Boolean functions that the kernel evaluates with `decide`, and SHALL prove that a verifier that accepts a certificate implies the property. A successful check SHALL produce a Lean theorem whose axioms are among `propext`, `Quot.sound` and `Classical.choice`.

Theorem: `Harel.Check.invariant_sound`
Theorem: `Harel.Check.witness_sound`
Theorem: `Harel.Check.deadlockFree_sound`
Theorem: `Harel.Check.neverDropped_sound`

#### Scenario: Theorem from a certificate
- **WHEN** the checker proves `always (total ≥ 0)` for a chart
- **THEN** the user obtains `theorem order_total_nonneg : Always order (total ≥ 0)`, and `#print axioms` lists at most the three allowed axioms

### Requirement: Opt-In Native Decide Tier
The checker SHALL offer an explicit opt-in that discharges a property with `native_decide`, for state spaces too large for kernel checking. Theorems obtained this way SHALL depend on `Lean.ofReduceBool`, and SHALL NOT be named by any requirement of this specification.

#### Scenario: Extra axiom visible
- **WHEN** a property is proven with the opt-in tier
- **THEN** `#print axioms` on it lists `Lean.ofReduceBool`
