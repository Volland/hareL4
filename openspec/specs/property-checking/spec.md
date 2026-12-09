# property-checking Specification

## Purpose
Lets a user establish properties of their own chart as Lean theorems, by running a checker in compiled code that emits a certificate and checking the certificate in the kernel, with no axiom beyond the allowed three.

## Requirements

### Requirement: Property Language
`Harel.Check` SHALL define properties of the snapshots a chart reaches by the relational start and macrosteps on a declared environment (a finite list of external events): `Always p`, `Reach p`, `Unreachable p`, `DeadlockFree` (some environment event fires in every reachable running snapshot) and `NeverDropped e S` (`e` fires whenever `S` is active in a reachable running snapshot), where `p` ranges over snapshots.

#### Scenario: Unreachable state
- **WHEN** a user states `Unreachable` of `inState "broken"` for the turnstile chart
- **THEN** it is a `Prop` about the chart's reachable snapshots

### Requirement: Finite Charts
The checker SHALL accept a chart whose datamodel decides equality of stores and values, whose reachable state space closes within a round budget, and whose starts and macrosteps stabilize within a fuel budget, such as a Null-datamodel chart. Otherwise it SHALL refuse with a reason. Native charts are refused until Native snapshots have decided equality.

#### Scenario: Unbounded integer refused
- **WHEN** a Native chart has a data item of type `int`
- **THEN** the checker refuses and names the data item

#### Scenario: Diverging chart refused
- **WHEN** stabilization does not end within the fuel budget
- **THEN** the checker refuses and names the events that lead there

### Requirement: Certificates
Each certificate SHALL carry a microstep `fuel` bound, covering termination and exact `Macrostep` closure via `macrostep_sound` and `macrostep_deterministic`, with no dependency on `Harel.Termination`. Invariant-style certificates (`Always`, `Unreachable`, `DeadlockFree`, `NeverDropped`) SHALL carry an exploration round budget, from which the verifier rebuilds an inductive invariant bucketed by state index. A `Reach p` certificate SHALL carry a trace of environment events.

#### Scenario: Witness for reachability
- **WHEN** the checker proves `Reach (inState "review")` for the order chart
- **THEN** its certificate holds the fuel bound and the event sequence `start`, `pay`, `authorized`

### Requirement: Kernel-Checked Certificate Verifiers
`Harel.Check` SHALL provide certificate verifiers as Boolean functions that the kernel evaluates with `decide +kernel`. It SHALL prove that a verifier that accepts a certificate implies the property. A successful check SHALL produce a Lean theorem whose axioms are among `propext`, `Quot.sound` and `Classical.choice`.

Theorem: `Harel.Check.invariant_sound`
Theorem: `Harel.Check.witness_sound`
Theorem: `Harel.Check.deadlockFree_sound`
Theorem: `Harel.Check.neverDropped_sound`

#### Scenario: Theorem from a certificate
- **WHEN** the checker proves an `Always` property of the order chart
- **THEN** the user obtains a theorem `Always order orderEnv p`, and `#print axioms` lists at most the three allowed axioms

### Requirement: Opt-In Native Decide Tier
The checker SHALL offer an explicit opt-in that discharges a property with `native_decide`, for state spaces too large for kernel checking. The opt-in SHALL be used only outside `Harel/`. Theorems obtained this way SHALL depend on the axiom that `native_decide` introduces, and SHALL NOT be named by any requirement of this specification.

#### Scenario: Extra axiom visible
- **WHEN** a property is proven with the opt-in tier
- **THEN** `#print axioms` on it lists the axiom `native_decide` introduced
