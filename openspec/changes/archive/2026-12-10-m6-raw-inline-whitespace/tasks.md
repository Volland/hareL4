# Tasks

## 1. Raw inline whitespace

- [x] 1.1 Make `Harel.Core.markupText` return a lone text node without trimming it. Done when `lake build` succeeds.
- [x] 1.2 Update the `#guard`s in `Tests/Tape.lean` for *Inline text is passed on raw*. Done when `lake test` passes.

## 2. Docs and release

- [x] 2.1 Update [[decisions#Markup values kept as XML fragments]]. Done when `tg check` and `tg ontology check` pass.
- [x] 2.2 Run `lake build`, `lake test`, `python3 scripts/check_theorems.py`, `openspec validate --all --strict`, `tg check`, `lat check`, `tg ontology check` and `tg trace step-semantics --gaps`. Done when all pass.
- Archive the change and release hareL4 0.1.4.
