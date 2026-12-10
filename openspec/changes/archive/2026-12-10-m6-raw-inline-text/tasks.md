# Tasks

## 1. Raw inline text

- [x] 1.1 Make `Harel.Core.markupText` return a lone text node as the text itself. Annotate it with `@tg: implements:: [[openspec:step-semantics#Inline Child Documents]]`. Done when `lake build` succeeds.
- [x] 1.2 Add `#guard`s in `Tests/Tape.lean` for *Inline text is passed on raw*, with its `@tg: verifies::`. Done when `lake test` passes.
- [x] 1.3 Re-run the IRP suite and the recorded differential. Done when `lake test` shows 161 of 161 IRP tests passing and `scripts/differential.py Tests/oracle/irp --baseline Tests/oracle/irp/baseline.tsv` shows no departure from the baseline.

## 2. Docs and release

- [x] 2.1 Update [[decisions#Markup values kept as XML fragments]] and `tg.md/capabilities.md`. Done when `tg check` and `tg ontology check` pass.
- [x] 2.2 Run `lake build`, `lake test`, `python3 scripts/check_theorems.py`, `openspec validate --all --strict`, `tg check`, `tg ontology check` and `tg trace step-semantics --gaps`. Done when all pass.
- Archive the change and release hareL4 0.1.3.
