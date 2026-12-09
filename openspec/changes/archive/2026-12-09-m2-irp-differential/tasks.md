# Tasks

## 1. Core

- [x] 1.1 Separate send and invoke counters and the session id in `Snapshot` and `ExState`; vertep's id scheme
- [x] 1.2 `<send>` id first, `sendid` on its `error.execution`, `exposed` flag on `Effect.send`
- [x] 1.3 Only the SCXML event I/O processor: type and target checks
- [x] 1.4 `done.state` events are platform events; `error.execution` carries `{kind, message}`
- [x] 1.5 `<data>` declared before values; `evalContent` for `<data>` and `<content>` text
- [x] 1.6 `done.invoke` removes its invocation; `parseDelay` accepts `.5s`

## 2. Oracle and corpus

- [x] 2.1 Translation of `<data>` values, `EvalContent`, `ExecScript`; numbers by value
- [x] 2.2 `Send` and `Invoke` rendering
- [x] 2.3 `tools/vertep-records`, corpus in `Tests/oracle/irp/`, `baseline.tsv`
- [x] 2.4 `scripts/differential.py --baseline` and the CI step
- [x] 2.5 `docs/harel-oracle.md`

## 3. Tests, docs and validation

- [x] 3.1 Unit tests in `Tests/StepSemantics.lean` and `Tests/Tape.lean`
- [x] 3.2 Update `tg.md`
- [x] 3.3 Run `lake build`, the checks, `openspec validate --all --strict`, `tg check`, `tg ontology check`
