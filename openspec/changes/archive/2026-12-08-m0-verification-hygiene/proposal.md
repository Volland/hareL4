# Proposal

## Why

Milestone M0 (`m0-core`) starts with the package every later library builds in. Before any semantics is written, the build must already refuse `sorry`, extra axioms, forbidden imports, dependencies and unstable toolchains, so no later change can slip past the rules. This change delivers the `verification-hygiene` capability; the roadmap's `m0-core` change is split into one change per capability (`m0-verification-hygiene`, `m0-chart-model`, `m0-datamodel`, `m0-step-semantics`).

Design rules touched (from `openspec/config.yaml`): 11 (Lean core and Std only, latest stable toolchain), 12 (three axioms, `warningAsError`, no `sorry`) and 14 (layering).

## What Changes

- A Lake package `hareL4` (`lakefile.lean`) with exactly the ten `lean_lib` targets `Harel.Core` … `Harel.Conformance`, each built with `warningAsError` and `autoImplicit` off, no `require`, licence `MIT OR Apache-2.0`, and `lean-toolchain` pinned to the latest stable Lean (`v4.36.0`).
- `scripts/check_theorems.py`: extracts requirement blocks, fails a proof-obligating requirement without a `Theorem:` line, and asks Lean (`Lean.collectAxioms`) whether each named theorem exists, is a theorem, and uses only `propext`, `Quot.sound`, `Classical.choice`.
- `scripts/check_layering.py`, `scripts/check_policy.sh` (toolchain, empty manifest, exact targets, licence, no `sorry` / `native_decide` / `partial def`) and `scripts/run_tests.sh` (compiles `Tests/`).
- `.github/workflows/ci.yml` running all of them.
- The theorem check applies to the capabilities whose milestone is delivered, listed in `scripts/delivered-capabilities.txt`; each later change adds its capability there when it is archived.

## Capabilities

### New Capabilities

### Modified Capabilities
- `verification-hygiene`: the theorem check is scoped to delivered capabilities, so the build is green while later milestones are still requirements.

## Impact

- tg.md sections: [[roadmap#Roadmap]] (change naming per capability), [[capabilities#Verification hygiene]].
- Binding decisions: [[decisions#Lean core and Std only]], [[decisions#One package with layered libraries]], [[decisions#Theorem-bound OpenSpec requirements]]; constraints [[constraints#Native decide adds an axiom]], [[constraints#vertep-lean builds without Mathlib]].
- Requirements implemented: `[[openspec:verification-hygiene#Theorem-Bound Requirements]]`, `#Axiom Hygiene`, `#Warnings Are Errors`, `#Dependency Policy`, `#Toolchain Policy`, `#Layered Libraries`, `#Layering Enforced`, `#Licence`.
