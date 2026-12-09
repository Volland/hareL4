# Proposal

## Why

M5's exit criterion is that example charts carry kernel-checked invariant and unreachability theorems that use only the three allowed axioms ([[roadmap#M5 Termination and property checking]]). The `termination` and `property-checking` capabilities name the requirements. This change delivers them, and adjusts the parts of those requirements that the proofs showed to be wrong or too strong.

Design rules touched (from `openspec/config.yaml`): core and Std only; total functions; no `sorry` and no `native_decide` in `Harel/`; layering (Termination on Core; Check on Core and Native).

## What Changes

- **Core.** `Preserves` is split:
  - `StepObligations` holds the per-construct obligations a microstep needs.
  - `CondKeeps` is the guard obligation, the only one that selection needs.

  This lets an invariant that depends on the event being processed be carried through single microsteps. The `EM` run lemmas move from `Harel.Native.Soundness` to `Harel.Core.Run`.
- **`Harel.Termination`.**
  - **`Producers`:** a syntactic over-approximation of the internal events a block can queue, proven sound (`execBlock_grows`).
  - **`Cert`:** `certify` computes ranks by longest-path relaxation over the internal causal graph, and `check` decides that they are valid. Eventless transitions are rejected. So is any handled `error.*` or `done.state.*` event, and any queued event without a known name. `<foreach>` is allowed, because ranks bound each body run.
  - **`Sound`:** `settle_terminates`. A lexicographic measure over queue counts per rank, plus a pending-invocations flag, decreases on every settle step.
  - **`Total`:** `certify_sound`; the fuel-free `startTotal` and `macrostepTotal`, found by least-fuel search; `startTotal_eq` and `macrostepTotal_eq`.
- **`Harel.Check`.**
  - **Properties:** the relational properties `Always`, `Reach`, `Unreachable`, `DeadlockFree` and `NeverDropped`, over a declared list of environment events.
  - **Exploration:** field-wise snapshot equality, proven sound; bucketed snapshot sets; a structurally recursive breadth-first explorer.
  - **Certificates and verifiers:** a certificate is the fuel plus a round budget, or the fuel plus an event trace. The verifiers are `checkAlways`, `checkUnreachable`, `checkDeadlockFree`, `checkNeverDropped` and `checkWitness`. Their soundness theorems are `invariant_sound`, `unreachable_sound`, `deadlockFree_sound`, `neverDropped_sound` and `witness_sound`.
  - **Compiled checker:** `certify`, `findWitness` and the `prove*` functions. They refuse with a reason: a diverging trace, an open state space, or a counterexample trace. For Native charts, the checker names the unbounded data item.
- **Tests.**
  - `Tests/Termination.lean`.
  - `Tests/Check.lean`: turnstile and order charts, whose theorems are checked with `decide +kernel`. It also has the opt-in `native_decide` tier.
