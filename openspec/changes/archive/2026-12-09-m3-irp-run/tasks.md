# Tasks

## 1. Corpus and translation

- [x] 1.1 Copy the IRP tests and manifest into `Tests/irp/` with their licence notice
- [x] 1.2 `conf:` translation, hosts and test runs (`Harel.Conformance.Irp`)
- [x] 1.3 `harel-irp`, `lake test`, CI

## 2. Datamodel and system

- [x] 2.1 Native params override `<data>`; `startsWith`
- [x] 2.2 Ended sessions drop their delayed sends; `http://www.w3.org/TR/scxml` invoke type

## 3. Manifest, tests, docs and validation

- [x] 3.1 `Tests/irp/applicability.tsv` and `scripts/check_irp_manifest.py`, with its self-test
- [x] 3.2 `Tests/Irp.lean`
- [x] 3.3 Update `tg.md`
- [x] 3.4 Run `lake build`, `lake test`, the checks, `openspec validate --all --strict`, `tg check`, `tg ontology check`
