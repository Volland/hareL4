# Tasks

## 1. Invoke error message

- [x] 1.1 Make `Plan.evalInvoke` raise the error of the most recent call, else the generic one, and re-prove `evalInvoke_g` and `evalInvoke_ok`. Done when `lake build` succeeds.
- [x] 1.2 Correct the guard *Failing type still evaluates the rest* and add the guards for *Invoke Error Message*. Done when `lake test` passes.

## 2. Docs and release

- [x] 2.1 Update [[decisions#Invoke evaluates every attribute before failing]]. Done when `tg check` and `tg ontology check` pass.
- [x] 2.2 Run `lake build`, `lake test`, `python3 scripts/check_theorems.py`, `openspec validate --all --strict`, `tg check`, `tg ontology check` and `tg trace step-semantics --gaps`. Done when all pass.
- Archive the change and release hareL4 0.1.6.
