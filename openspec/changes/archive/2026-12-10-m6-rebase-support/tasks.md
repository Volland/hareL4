# Tasks

## 1. Invoke evaluation order

- [x] 1.1 Add `EM.attempt` and rewrite `Harel.Core.Plan.evalInvoke` as id (throw at once), then attempted type, src, content and payload, then throw the last error. Annotate it with `@tg: implements:: [[openspec:step-semantics#Invoke Evaluation Order]]`. Done when `lake build Harel.Core` succeeds.
- [x] 1.2 Repair the proofs that read `evalInvoke`:
  - add `EMOk.attempt` and update `evalInvoke_ok` (`Harel/Native/Soundness.lean`);
  - update `evalInvoke_g` with `EMQ.tryCatch'` (`Harel/Termination/Sound.lean`);
  - update `invokeStep` (`Harel/Core/Invariant.lean`).

  Done when `lake build` succeeds.
- [x] 1.3 Add Tape `#guard`s in `Tests/Tape.lean` for *Failing type still evaluates the rest* and *Failing idlocation stops the invoke*, each with `@tg: verifies:: [[openspec:step-semantics#Invoke Evaluation Order#…]]`. Done when `lake test` passes.
- [x] 1.4 Re-run the IRP suite and the recorded differential. Done when `lake test` shows 161 of 161 IRP tests passing and `scripts/differential.py Tests/oracle/irp --baseline Tests/oracle/irp/baseline.tsv` shows no departure from the baseline.

## 2. Budgeted traced macrostep

- [x] 2.1 Define `BResult`, `settleB`, `startB` and `macrostepB` in `Harel/Core/Trace.lean`, with the charge points of design.md. Annotate `macrostepB` with `@tg: implements:: [[openspec:step-semantics#Budgeted Macrostep]]`. Done when `lake build Harel.Core` succeeds.
- [x] 2.2 Define `charges` and prove `settleB_within` and `settleB_enough`. Then state and prove `Harel.Core.Interp.macrostepB_within`, `Harel.Core.Interp.macrostepB_enough`, `Harel.Core.Interp.startB_within` and `Harel.Core.Interp.startB_enough`. Annotate them with `@tg: implements:: [[openspec:step-semantics#Budget Agreement]]`. Done when `python3 scripts/check_theorems.py` lists all four with only the allowed axioms.
- [x] 2.3 Add `#guard`s in `Tests/StepSemantics.lean`:
  - *Partial macrostep*: an eventless cycle under budget 3;
  - *Within the budget*: a finishing macrostep compared with `macrostepT`.

  Annotate each with its `@tg: verifies::`. Done when `lake test` passes.

## 3. Session cancellation

- [x] 3.1 Define `Harel.Core.Interp.cancel` (`@tg: implements:: [[openspec:step-semantics#Session Cancellation]]`) and the relation `Harel.Core.Spec.Cancel` (`@tg: implements:: [[openspec:step-semantics#Cancellation Specified]]`). Done when `lake build Harel.Core` succeeds.
- [x] 3.2 State and prove `Harel.Core.Interp.cancel_sound`, `Harel.Core.Interp.cancel_complete` and `Harel.Core.Spec.cancel_deterministic`. Done when `python3 scripts/check_theorems.py` lists all three with only the allowed axioms.
- [x] 3.3 Add `#guard`s in `Tests/StepSemantics.lean`, each with its `@tg: verifies::`:
  - *Cancel exits every state*: nested states with an active invocation;
  - *Cancel of a finished session*;
  - *Interpreter and rule agree*: an `example` using `cancel_sound`.

  Done when `lake test` passes.

## 4. Oracle

- [x] 4.1 Read `options.microstep_budget` from `Start` inputs in `Harel/Conformance/Records.lean`. Done when a `#guard` in `Tests/Oracle.lean` reads 10000 from a corpus record.
- [x] 4.2 In `replayRecords`:
  - replay with `startB`/`macrostepB` under the record's budget (else `--budget`) and fuel `2·B + 2`;
  - write `{"budgetExceeded": B, "trace": …}` on exhaustion;
  - replay `.cancel` with `Interp.cancel` and a `SessionDone` with `cancelled: true`.

  Annotate it with `@tg: implements:: [[openspec:conformance#Oracle Budget And Cancel]]`. Done when `lake build harel-oracle` succeeds.
- [x] 4.3 Add tests in `Tests/Oracle.lean` for *Budget exhausted* and *Cancelled session*, built from small hand-written records, with `@tg: verifies::` annotations. Done when `lake test` passes.
- [x] 4.4 Update `docs/harel-oracle.md`: `--budget` is now the fallback microstep budget, and the doc describes the `budgetExceeded` line and the `Cancel` replay. Done when the doc no longer says that cancellation cannot be replayed.

## 5. Docs and graph

- [x] 5.1 Record the decisions in `tg.md/decisions.md`:
  - Update [[decisions#Invoke evaluates every attribute before failing]] (id first; content before payload), [[decisions#Budgeted traced macrostep]] (charge points, `amends:: [[decisions#Traced interpreter beside the plain one]]`) and [[decisions#Session cancellation in the core]] (the rejected `Status.cancelled` option).
  - Add `constrains::` lines to [[constraints#vertep journals must replay]], [[constraints#Macrosteps can diverge]] and [[constraints#W3C SCXML Recommendation]].

  Done when `tg ontology check` passes.
- [x] 5.2 Update `tg.md/capabilities.md` (Step semantics and Conformance, naming change `m6-rebase-support`) and `tg.md/roadmap.md` (M6 progress). Done when `tg check` passes.

## 6. Verification

- [x] 6.1 Run `lake build`, `lake test`, `python3 scripts/check_theorems.py`, `openspec validate --all --strict`, `tg check`, `tg validate --vault tg.md --schema-folder Types`, `tg ontology check`, `tg trace step-semantics --gaps` and `tg trace conformance --gaps`, and close every gap they report. Done when all pass.

## Workflow follow-up

- Archive the change and release hareL4 0.1.2.
- In vertep (`hareL4-rebase`, task 2.6):
  - pin the release;
  - map the bridge oracle's budget and cancel lines;
  - remove the cancel and budget exclusions from `differential.rs`;
  - re-run the generated differential through hareL4.
