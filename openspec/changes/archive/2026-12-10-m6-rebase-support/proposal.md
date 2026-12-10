# Proposal

## Why

The vertep bridge (vertep change `hareL4-rebase`, stage 2) replays vertep's journals through hareL4. It found three places where hareL4 cannot yet give what a vertep journal records. On 2026-12-10 the user decided all three in hareL4's favour of matching vertep:

- **Invoke order.** A failing `<invoke>` issues different datamodel requests.
- **Budget.** A macrostep that runs out of the microstep budget has no partial result.
- **Cancel.** A cancelled session cannot be replayed at all.

Until they are in place, the bridge's differential has to skip cancel inputs and budget-exceeded runs, and the generated differential stops at the first `<invoke typeexpr>` that fails. These are vertep tasks 2.4 and 2.6.

Milestone: m6 (vertep rebase support). Design rules touched:
- **Rule 1 (relational spec and interpreter):** cancellation gets a spec rule with soundness, completeness and determinism theorems.
- **Rule 4 (effect-pure core):** both new operations return effects and perform none.
- **Rule 7 (fuel):** the budgeted mode still takes fuel and adds a budget beside it.

No rule is broken, so no superseding Decision is needed.

## What Changes

- **Invoke evaluation order.** `<invoke>` takes its id first; if storing the id at `idlocation` fails, it stops there.
  - It then evaluates `type`/`typeexpr`, `src`/`srcexpr`, the content and the payload (`namelist`, then `<param>`s). Each of these is evaluated even after an earlier one has failed.
  - When any of them failed, it raises one `error.execution` carrying the last error, and the invocation does not start.
  - Today hareL4 evaluates type, src, id, payload, content and stops at the first error.
- **Budgeted traced macrostep.** `Interp.startB` and `Interp.macrostepB` take fuel and a microstep budget. They return the traced result and, when the budget runs out, the partial macrostep: the microsteps taken, the snapshot reached and the effects so far.
  - The budget charges every microstep that takes transitions, the external one included, and every internal event, whether or not it enables a transition.
  - The entry of the initial configuration, an external event that enables nothing, and invocation rounds are not charged.
  - Theorems link the budgeted mode to `startT`/`macrostepT` both ways.
- **Session cancellation.** `Interp.cancel` exits a running session's configuration in exit order, running `onexit` and returning `uninvoke` for active invocations. It then evaluates the `donedata` of an active top-level final state, clears the internal queue and marks the session done. A session that is not running is returned unchanged. A relation `Spec.Cancel` describes it, with soundness, completeness and determinism theorems.
- **`harel-oracle`.**
  - It takes the budget from the record's start options (`microstep_budget`), falling back to `--budget`.
  - A run that exhausts the budget is written as `{"budgetExceeded": B, "trace": PARTIAL}`, which is vertep's format.
  - A `Cancel` input is replayed with `Interp.cancel`, and its trace ends with `SessionDone {data, cancelled: true}`.

Nothing is **BREAKING** for charts that do not fail inside `<invoke>`. For those that do, the datamodel requests and the error's data change.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `step-semantics`: adds *Invoke Evaluation Order*, *Budgeted Macrostep*, *Budget Agreement*, *Session Cancellation* and *Cancellation Specified*.
- `conformance`: adds *Oracle Budget And Cancel*: how `harel-oracle` writes exhausted runs and replays cancellation.

## Impact

- **Code:**
  - `Harel/Core/Plan.lean`: `evalInvoke`.
  - `Harel/Core/Trace.lean`: `settleB`, `startB`, `macrostepB`.
  - `Harel/Core/Step.lean` and `Harel/Core/Sound.lean`: `cancel`, `Spec.Cancel`.
  - The proofs that read `evalInvoke`: `Harel/Core/Invariant.lean`, `Harel/Native/Soundness.lean` and `Harel/Termination/Sound.lean`.
  - `Harel/Conformance/Oracle.lean`, `Harel/Conformance/Records.lean`, `docs/harel-oracle.md`, and `Tests/`.
- **Requirements:**
  - [[openspec:step-semantics#Invoke Evaluation Order]], [[openspec:step-semantics#Budgeted Macrostep]], [[openspec:step-semantics#Budget Agreement]], [[openspec:step-semantics#Session Cancellation]] and [[openspec:step-semantics#Cancellation Specified]] (added).
  - [[openspec:conformance#Oracle Budget And Cancel]] (added).
  - [[openspec:step-semantics#Generated Identifiers]] (now also true of `<invoke>`, whose id was evaluated after `type` and `src`).
- **tg.md:**
  - [[capabilities#Step semantics]] and [[capabilities#Conformance]].
  - The decisions [[decisions#Invoke evaluates every attribute before failing]], [[decisions#Budgeted traced macrostep]] and [[decisions#Session cancellation in the core]], all `motivated_by:: [[constraints#vertep journals must replay]]`.
  - [[decisions#Traced interpreter beside the plain one]] and [[decisions#Fuel counts stabilisation steps]] bind the budgeted mode.
  - [[roadmap#M6 DSL and vertep rebase]].
- **Downstream:** a hareL4 release that vertep pins, for vertep tasks 2.4 and 2.6.
- **Unchanged:** the system layer, which keeps its own child-session handling.
