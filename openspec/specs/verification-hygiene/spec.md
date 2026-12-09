# verification-hygiene Specification

## Purpose
Keeps hareL4 a pure, proven Lean 4 library: one Lake package with layered libraries, no dependency beyond Lean core and `Std`, no `sorry`, a fixed set of axioms, and a spec whose proof obligations are checked by the build.

## Requirements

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

### Requirement: Warnings Are Errors
Every library target of the package SHALL build with `warningAsError` and `autoImplicit` disabled, so that a `sorry` anywhere fails the build, not only in named theorems.

#### Scenario: Stray sorry
- **WHEN** a helper lemma that no requirement names contains `sorry`
- **THEN** `lake build` fails

### Requirement: Dependency Policy
The hareL4 package SHALL depend only on the Lean toolchain's core library and `Std`. It SHALL NOT depend on Mathlib or Batteries. A bridge to Mathlib, if one is written, SHALL be a separate package that depends on hareL4.

#### Scenario: Manifest inspected
- **WHEN** `lake-manifest.json` is inspected
- **THEN** it lists no packages

### Requirement: Toolchain Policy
The package SHALL pin one Lean toolchain in `lean-toolchain`, and that toolchain SHALL be the latest stable Lean release at the time it is bumped.

#### Scenario: Release candidate refused
- **WHEN** `lean-toolchain` names a release candidate or nightly
- **THEN** the CI toolchain check fails

### Requirement: Layered Libraries
The package SHALL be one Lake package `hareL4` with root namespace `Harel` and the `lean_lib` targets `Harel.Core`, `Harel.Termination`, `Harel.Native`, `Harel.Tape`, `Harel.System`, `Harel.Xml`, `Harel.Scxml`, `Harel.Check`, `Harel.Dsl` and `Harel.Conformance`.

#### Scenario: Targets listed
- **WHEN** the lakefile is inspected
- **THEN** it declares exactly these library targets

### Requirement: Layering Enforced
CI SHALL fail when a module imports a library its layer may not use. `Harel.Core` and `Harel.Xml` import no other `Harel` library. `Harel.Termination`, `Harel.Native`, `Harel.Tape` and `Harel.System` import only `Harel.Core`. `Harel.Scxml` imports only `Harel.Core` and `Harel.Xml`. `Harel.Check` imports only `Harel.Core` and `Harel.Native`. `Harel.Dsl` imports only `Harel.Core`, `Harel.Native`, `Harel.Xml` and `Harel.Scxml`.

#### Scenario: Core stays independent
- **WHEN** a module under `Harel.Core` imports `Harel.Xml`
- **THEN** the CI layering check fails

### Requirement: Licence
The package SHALL be licensed `MIT OR Apache-2.0`, with both licence texts at the repository root.

#### Scenario: Licence files
- **WHEN** the repository root is listed
- **THEN** it holds `LICENSE-MIT` and `LICENSE-APACHE`, and the Lake package declares `MIT OR Apache-2.0`
