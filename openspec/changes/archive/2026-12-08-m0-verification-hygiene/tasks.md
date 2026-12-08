# Tasks

## 1. Package

- [x] 1.1 `lakefile.lean` with the ten `lean_lib` targets, `warningAsError`, `autoImplicit` off, no `require`, licence `MIT OR Apache-2.0`; annotate with `@tg: implements::` for Licence, Dependency Policy, Warnings Are Errors and Layered Libraries
- [x] 1.2 `lean-toolchain` pinned to `leanprover/lean4:v4.36.0` (latest stable)
- [x] 1.3 Root module for each library

## 2. Checks

- [x] 2.1 `scripts/check_theorems.py` (Theorem-Bound Requirements, Axiom Hygiene) scoped by `scripts/delivered-capabilities.txt`
- [x] 2.2 `scripts/check_layering.py` (Layering Enforced)
- [x] 2.3 `scripts/check_policy.sh` (Toolchain Policy, Dependency Policy, Layered Libraries, Licence, stray `sorry`)
- [x] 2.4 `scripts/run_tests.sh` and `Tests/`
- [x] 2.5 `.github/workflows/ci.yml`
- [x] 2.6 `scripts/test_checks.sh`: one failing case per scenario, annotated `@tg: verifies::`

## 3. Docs and validation

- [x] 3.1 Record the per-capability change naming in `tg.md/roadmap.md` and update `tg.md/capabilities.md`
- [x] 3.2 Run `lake build`, the checks, `openspec validate --all --strict`, `tg check`, `lat check`, `tg ontology check`
