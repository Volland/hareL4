# Design

## Context

- **Traced interpreter.** `Harel/Core/Trace.lean` defines `settleT`, `startT` and `macrostepT`.
  - They mirror `settle`/`start`/`macrostep`, take fuel and record a `MicroRec` per microstep.
  - Every internal event is recorded, even one that enables nothing. The external event's microstep is recorded first, even when it takes no transitions.
  - `settleT_fst`, `startT_plain` and `macrostepT_plain` tie them to the plain interpreter, which `Sound.lean` ties to the relational spec.
- **Halting.**
  - `haltInstrs c s` is `exitInstrs s.config s.config`: per state, in reverse document order, its `onexit` blocks and then `.uninvoke`.
  - `finish` evaluates the top-level final state's `donedata` and sets `status := .done`.
  - `Spec.Settle.halt` is the relational form of the two.
- **Invoke.** `Plan.evalInvoke` evaluates type, src, id, payload and content in `EM` and stops at the first `throw`. Three proofs read it:
  - `Invariant.lean:73` (`invokeStep`);
  - `Native/Soundness.lean:1034` (`evalInvoke_ok`, by `EMOk.bind'`);
  - `Termination/Sound.lean:353` (`evalInvoke_g`).
- **vertep's behaviour** (vertep-lean `Step.lean`, matching Rust):
  - `startInvoke`: id first, then type, src, content and payload, each attempted; one `queueError` at the end.
  - `charge`: called from `microstep` for every microstep, external included, and for an internal event that enables nothing.
  - `exitInterpreter true`: onexit and uninvoke per state in reverse, `donedata`, `SessionDone(cancelled)`, internal queue cleared.
- **`harel-oracle` today.**
  - It treats `--budget` as fuel and reports `outOfFuel` as an error.
  - It fails a `Cancel` record outright.
  - The recorded IRP corpus has neither case. vertep's generated differential has both.

## Goals / Non-Goals

**Goals:**
- Issue exactly vertep's requests and effects for a failing `<invoke>`, an exhausted budget and a cancelled session, so vertep's journals replay through hareL4 (vertep tasks 2.4 and 2.6).
- Keep every new operation effect-pure, total, structurally recursive and proven, with no new axioms and no Mathlib, Batteries, `partial` or `native_decide`.

**Non-Goals:**
- Replacing fuel with the budget in the plain interpreter or in the relational spec.
- A cancel operation in `Harel.System`; child sessions keep their current handling.
- A relational spec for budgeted runs. The budgeted mode is tied to the traced interpreter, which is already tied to the spec.
- vertep-side work: the bridge oracle, the Rust validator and the exclusions in its differential.

## Decisions

### Invoke evaluates every attribute before failing

`evalInvoke` becomes:

1. `evalIdSpec`. A failure throws at once, because the id is stored before anything else is evaluated, as *Generated Identifiers* already requires.
2. `attempt (evalOpt ctx inv.type)`, `attempt (evalOpt ctx inv.src)`, `attempt content` and `attempt (evalPayload …)`, in that order.
   - `EM.attempt m := tryCatch (Except.ok <$> m) (pure ∘ Except.error)` turns a throw into a value.
   - The store and the requests the failed part made are kept.
3. If any attempt failed, throw the last error. Otherwise return the tuple as today.

Content is now evaluated before the payload, as vertep does. The error carries the last failure's value, which is what vertep's `lastError` puts in the event.

- **Variants:** independent of `Variant`; no selection is involved.
- **Erratum:** none. Appendix D does not describe evaluating invoke arguments.
- **Purity and totality:** it remains an `EM` computation with no recursion.
- **Proofs:**
  - `Native.Soundness` gets a general `EMOk.attempt` lemma, which `evalInvoke_ok` uses in place of `bind'` on the four attempted parts.
  - `Termination.Sound` uses the existing `EMQ.tryCatch'`.
  - `Invariant.invokeStep` keeps its statement: the failing branch still raises an error and adds nothing.

- motivated_by:: [[constraints#vertep journals must replay]]

<option id="evaluate-all" outcome="chosen">

Attempt each part, then throw the last error: the requests and the error match vertep.

</option>

<option id="first-error" outcome="rejected">

Keep stopping at the first failure and list the difference in vertep's bridge baseline: every journal with a failing `<invoke>` would stay unreplayable.

</option>

### Budgeted traced macrostep

`settleB v c fuel b m` follows `settleT` step for step and also counts down a remaining budget `b`. It returns `Option (Mach × List MicroRec × Bool)`, where the flag means exhausted.

- **Selecting before charging.** It calls `select` and `apply` directly rather than `microstepT`, so that it can charge between them. A guard's requests happen before the charge, as in vertep.
- **Eventless microstep that fires.** With `b = 0` it stops: exhausted, at the `select` result and without the record. Otherwise it records, applies and recurses with `b - 1`.
- **Internal event.** After `pop` and `bind`, it selects. With `b = 0` it stops exhausted at the `select` result. Otherwise it records, and applies only when the event enables transitions. Every internal event is charged.
- **Halt, done, invocation rounds and fuel** are as in `settleT`. An invocation round is not charged.
- **`startB fuel B`** runs the uncharged start entry, then `settleB` with `B`.
- **`macrostepB fuel B`** binds the event and selects it. It charges only if the event enables transitions, and with `B = 0` it stops exhausted before applying them. An event that enables nothing is recorded without a charge. Then it runs `settleB` with the budget that is left.
- **Result type.** `BResult = ok s effs micro | exhausted s effs micro | outOfFuel`. On exhaustion, `s` and `effs` are the snapshot and effects at the stop.

Theorems in `Harel/Core/Trace.lean`:

- **`settleB_within`:** `settleB … = some (m, rs, false)` gives `settleT … = some (m, rs)`.
- **`settleB_enough`:** `settleT f m = some (m', rs)` and `charges rs ≤ b` give `settleB f b m = some (m', rs, false)`. Here `charges` counts every record of a settle, since each one is charged.
- **`macrostepB_within` and `macrostepB_enough`** (and the `startB_*` pair) lift them. The macrostep's charge count leaves out the first record when it has no transitions.

Properties of the design:
- **Variants:** stated and proven for every `Variant`. The budget never looks at selection, and the agreement is with `macrostepT` for the same variant.
- **Erratum:** none.
- **Totality:** recursion is on `fuel`, exactly as in `settleT`, so it is structural. The budget only adds a way to stop early. `harel-oracle` passes `fuel = 2·B + 2`, which is enough because every iteration but an invocation round charges, and an invocation round that loops is followed by a charged step. A shortfall would still appear as `outOfFuel`, not as a wrong result.
- **Purity:** the result returns effects and performs none.

- motivated_by:: [[constraints#vertep journals must replay]]
- amends:: [[decisions#Traced interpreter beside the plain one]]

<option id="settleB" outcome="chosen">

A separate `settleB` beside `settleT`, with two agreement theorems: `settleT` and its proofs stay untouched.

</option>

<option id="settleT-param" outcome="rejected">

Give `settleT` an optional budget: every existing `settleT` lemma would have to carry the budget along.

</option>

<option id="budget-as-fuel" outcome="rejected">

Read vertep's budget as hareL4's fuel. Fuel also counts invocation rounds and charges internal events at a different point, and `outOfFuel` returns no partial macrostep.

</option>

### Session cancellation in the core

`Interp.cancel c s : Snapshot × List Effect` is defined as:

- When `s.status = .running`: let `m := finish c (runInstrs c ⟨s, []⟩ (haltInstrs c s)) s.config`, and return `{m.snap with internal := []}` with `m.effs`.
- Otherwise: `(s, [])`.

`Spec.Cancel` has two rules:
- `running`: `RunI` over `haltInstrs`, then `finish`, then the queue cleared. It mirrors `Spec.Settle.halt`.
- `notRunning`: the snapshot unchanged, with no effects.

`cancel_sound` and `cancel_complete` come from `runI_iff`, as the settle theorems do. `cancel_deterministic` follows from completeness.

The cancelled flag is not stored in the snapshot. `harel-oracle` knows its input was a `Cancel`, and writes `cancelled: true` on the `SessionDone` it adds.

Properties of the design:
- **Variants:** independent of `Variant`.
- **Erratum:** none. W3C SCXML leaves cancellation to the platform. Exiting the configuration is the Appendix D `exitInterpreter` procedure.
- **Totality:** `cancel` is total and runs a finite instruction list.
- **Purity:** effects are returned.
- **Data:** it reuses `haltInstrs` and `finish`, so `onexit`, `uninvoke` and `donedata` follow the halt path already proven.

- motivated_by:: [[constraints#vertep journals must replay]]

<option id="core-cancel" outcome="chosen">

A total `cancel` with a two-rule relation, which reuses the halt instructions.

</option>

<option id="status-cancelled" outcome="rejected">

A `Status.cancelled` constructor: every match on `Status` in the core, Native, Termination and System proofs would change, for a flag only the oracle reads.

</option>

<option id="settle-halt" outcome="rejected">

Set `status := .halted` and call `settle`. The result would carry a fuel parameter it never needs, and `cancel` would no longer be total without fuel.

</option>

### Oracle budget and cancel

- `Records.inputOf` also reads `options.microstep_budget` from the `Start` input.
- `replayRecords` keeps the run's budget, which is the record's or else `--budget`, and replays with `startB`/`macrostepB` and fuel `2·B + 2`.
  - `exhausted` is written as `{"budgetExceeded": B, "trace": T}`, where `T` is `traceJson` of the partial result with `terminated: false`. Later records continue from the partial snapshot; vertep records none after an exhausted macrostep.
  - `.cancel` runs `Interp.cancel` on the current snapshot. `traceJson` takes a `cancelled` flag for the `SessionDone` it adds.
- Tape translation of a cancel's `setEnvironment` request is unchanged, because it already has no Tape counterpart and is dropped.

The code is annotated `implements:: [[openspec:conformance#Oracle Budget And Cancel]]`.

### Constraints

- [[constraints#vertep journals must replay]] `constrains::` all three decisions above. It binds the requests, effects and traces to what vertep's journals record.
- [[constraints#Macrosteps can diverge]] `constrains::` the budgeted macrostep. It binds it to keep fuel, so termination stays structural and the plain interpreter keeps `outOfFuel`.
- [[constraints#W3C SCXML Recommendation]] `constrains::` the invoke order and cancellation. It binds them to `error.execution` with no invocation (6.4), and to the `exitInterpreter` procedure (Appendix D).

## Risks / Trade-offs

- **[Side effects after an invoke error]** An expression evaluated after an earlier one failed can have effects visible to the chart under ECMAScript. If W3C SCXML 6.4's "terminate processing" is read strictly, that is a difference. Native, Null and Tape expressions are free of side effects, so no IRP outcome changes. The CI IRP run (161 of 161) confirms this.
- **[`evalInvoke_ok` proof churn]** The Native soundness proof walks `evalInvoke` bind by bind, and the attempted parts change its shape. **Mitigation:** prove `EMOk.attempt` once, generic in the computation, so `evalInvoke_ok` changes only locally.
- **[Fuel bound for the oracle]** `2·B + 2` is argued in this design but not proven. A wrong bound shows up as an `outOfFuel` error line, never as a wrong trace, so it fails loudly in the differential.
- **[vertep's budget semantics drift]** The charge points copy vertep-lean's `charge` calls of today. Vertep's generated differential through the bridge (task 2.6) is the check that they stay equal.
