# Tasks

## 1. Undefined event data

- [x] 1.1 Make `bindEvent` of the Tape datamodel drop `undefined` event data from its request. Done when `lake build` succeeds.
- [x] 1.2 Add a `#guard` in `Tests/Tape.lean` for *Undefined event data is no data*, with its `@tg: verifies::`. Done when `lake test` passes.

## 2. Docs and release

- [x] 2.1 Update [[decisions#Tape speaks hareL4's requests and the oracle translates]]. Done when `tg check` and `tg ontology check` pass.
- [x] 2.2 Run `lake build`, `lake test`, `python3 scripts/check_theorems.py`, `openspec validate --all --strict`, `tg check`, `tg ontology check` and `tg trace datamodel --gaps`. Done when all pass.
- Archive the change and release hareL4 0.1.5.
