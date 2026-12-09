# Tasks

## 1. Core

- [x] 1.1 `Harel.Core.Invariant`: `Preserves` and `Spec.macrostep_preserves`
- [x] 1.2 `historyBody` only for history states

## 2. Native types

- [x] 2.1 `Fault`: type faults and value faults
- [x] 2.2 Types, subtyping and its soundness (`Harel.Native.Types`)
- [x] 2.3 Expression and location typing with `eval_sound` (`Harel.Native.Typing`)
- [x] 2.4 Signatures, the chart judgement and `check_iff` (`Harel.Native.Check`)
- [x] 2.5 `exec_sound`, `preserves`, `macrostep_sound`, `store_preserved`, `events_conform` (`Harel.Native.Soundness`)

## 3. Tests, docs and validation

- [x] 3.1 `Tests/Typing.lean`
- [x] 3.2 Add `native-datamodel` to `scripts/delivered-capabilities.txt`
- [x] 3.3 Update `tg.md`
- [x] 3.4 Run `lake build`, `lake test`, the checks, `openspec validate --all --strict`, `tg check`, `tg ontology check`
