# Tasks

## 1. Datamodel interface

- [x] 1.1 Fallible operations return `Except DmError α × Store`; adapt `Exec`, `Select`, `Plan`, `Null` and test datamodels

## 2. Traced interpreter

- [x] 2.1 `microstepT`, `settleT`, `startT`, `macrostepT` in `Harel.Core.Trace`
- [x] 2.2 `settleT_fst`, `startT_plain`, `macrostepT_plain`

## 3. Tape

- [x] 3.1 `TVal`, `Req`, `Ans`, `Entry`, `Fault`, `Store` and `Tape lang` with a lawful codec
- [x] 3.2 `replayStart`, `replayStep`, `ReplayError` and `step_deterministic`

## 4. Oracle

- [x] 4.1 Read vertep records and translate requests (`Harel.Conformance.Records`)
- [x] 4.2 Replay, render traces, compare (`Harel.Conformance.Oracle`) and `lake exe harel-oracle`
- [x] 4.3 Document the format in `docs/harel-oracle.md`

## 5. Tests, docs and validation

- [x] 5.1 `Tests/Tape.lean` and `Tests/Oracle.lean` with vertep's corpus in `Tests/oracle/`
- [x] 5.2 Add `datamodel` to `scripts/delivered-capabilities.txt`
- [x] 5.3 Update `tg.md`
- [x] 5.4 Run `lake build`, the checks, `openspec validate --all --strict`, `tg check`, `tg ontology check`
