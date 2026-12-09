# Tasks

## 1. Normalisation

- [x] 1.1 `Harel.Conformance.Irp.normalises` and `harel-irp --normalise`, annotated `implements:: [[openspec:scxml-format#Document Normalisation Tested]]` and `verifies:: [[openspec:scxml-format#Document Normalisation Tested#IRP corpus]]`
- [x] 1.2 Run it in `lake test` and CI

## 2. Trace

- [x] 2.1 `implements::` annotations for IRP Manifest, Fault Classification, Untyped Charts Still Run, Certificates, Opt-In Native Decide Tier, Unreachable Targets In A System, Legal Sessions In A System and Other Invoke Types
- [x] 2.2 Tests for the *Macrostep Invariants* scenarios, *Child sessions legal*, and an invoke handled by the host

## 3. README and validation

- [x] 3.1 README status, compiled examples (`Tests/Readme.lean`), roadmap status
- [x] 3.2 Run `lake build`, `lake test`, the checks, `openspec validate --all --strict`, `tg check`, `tg ontology check` and `tg trace --gaps`
