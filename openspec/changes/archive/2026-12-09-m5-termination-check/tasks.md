# Tasks

## 1. Core

- [x] 1.1 Split `Preserves` into `StepObligations` and `CondKeeps`
- [x] 1.2 Move the `EM` run lemmas to `Harel.Core.Run`

## 2. Termination

- [x] 2.1 Producer analysis and `execBlock_grows` (`Harel.Termination.Producers`)
- [x] 2.2 `certify` and `check` (`Harel.Termination.Cert`)
- [x] 2.3 Lexicographic measure and `settle_terminates` (`Harel.Termination.Sound`)
- [x] 2.4 `certify_sound`, `startTotal`, `macrostepTotal` and their `_eq` theorems (`Harel.Termination.Total`)

## 3. Property checking

- [x] 3.1 Properties, snapshot equality and exploration (`Harel.Check.Props`)
- [x] 3.2 Verifiers and their soundness (`Harel.Check.Sound`)
- [x] 3.3 Compiled checker and refusals (`Harel.Check.Checker`)

## 4. Tests, docs and validation

- [x] 4.1 `Tests/Termination.lean` and `Tests/Check.lean`
- [x] 4.2 Add `termination` and `property-checking` to `scripts/delivered-capabilities.txt`
- [x] 4.3 Update `tg.md`
