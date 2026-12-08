## MODIFIED Requirements

### Requirement: Theorem-Bound Requirements
Every requirement in `openspec/specs` that obligates a formal proof (written with the proof-obligation modal phrase in `openspec/config.yaml`) SHALL list each discharging Lean theorem on its own `Theorem: ` line with the fully qualified name in backticks. CI SHALL extract these requirement blocks for every capability listed in `scripts/delivered-capabilities.txt` and fail when a proof-obligating requirement lacks a `Theorem:` line or names a missing or non-theorem declaration.

#### Scenario: Missing theorem
- **WHEN** a requirement names `Theorem: ` `Harel.Spec.macrostep_deterministic` and no such declaration exists
- **THEN** the CI theorem check fails and reports the requirement and the missing name

#### Scenario: Requirement without a named theorem
- **WHEN** a proof-obligating requirement has no `Theorem:` line
- **THEN** the CI theorem check fails and reports the requirement

#### Scenario: Undelivered capability
- **WHEN** a capability's milestone is not delivered and it is absent from `scripts/delivered-capabilities.txt`
- **THEN** the theorem check skips its requirements, and adding it to the list makes them binding

### Requirement: Axiom Hygiene
Every theorem named by a requirement SHALL depend on no axioms other than `propext`, `Quot.sound` and `Classical.choice`. CI SHALL check this with `#print axioms` (or the equivalent `Lean.collectAxioms`) on each named theorem, and fail on any other axiom, including `sorryAx`, `Lean.ofReduceBool` and the auxiliary axioms that `native_decide` declares.

#### Scenario: Sorry rejected
- **WHEN** a named theorem's proof uses `sorry`
- **THEN** the axiom check reports `sorryAx` and CI fails

#### Scenario: native_decide rejected in the core
- **WHEN** a named theorem's proof uses `native_decide`
- **THEN** the axiom check reports the axiom `native_decide` introduced (`Lean.ofReduceBool` or a `._native.native_decide` auxiliary axiom) and CI fails
