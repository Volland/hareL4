# Tasks

## 1. Chart IR and core

- [x] 1.1 `Content.markup` and `markupText`; `evalContent` of markup
- [x] 1.2 `Action.assign` takes a `Content`
- [x] 1.3 `Effect.invoke` content; inline child documents unevaluated
- [x] 1.4 No forwarding of a `done.invoke` to the finished invocation

## 2. SCXML format

- [x] 2.1 Import markup in `<content>`, `<data>` and `<assign>`; text in `<assign>`
- [x] 2.2 Export, reflection (`scxml_file%`) and the round-trip proofs

## 3. Tape, oracle and corpus

- [x] 3.1 A declaration with a value answers an assignment of it
- [x] 3.2 Render invoke type, content and `Forward` origin
- [x] 3.3 Regenerate `Tests/oracle/irp/baseline.tsv`

## 4. Tests, docs and validation

- [x] 4.1 Tests in `Tests/Scxml.lean`, `Tests/Tape.lean`, `Tests/StepSemantics.lean`
- [x] 4.2 `docs/harel-oracle.md` and `tg.md`
- [x] 4.3 Run `lake build`, the checks, `openspec validate --all --strict`, `tg check`, `tg ontology check`
