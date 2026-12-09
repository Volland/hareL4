# Proposal

## Why

M3 runs the W3C IRP suite natively in Lean ([[roadmap#M3 Native, system and IRP]]). Many IRP tests send, delay, cancel and invoke, so they need a system around the core session: event routing, a clock, timers and child sessions. This change delivers that system layer with its theorems. The IRP run itself is the next change.

Design rules touched (from `openspec/config.yaml`): an effect-pure core whose effects a system performs; total functions; core and Std only.

## What Changes

- **Core start from any snapshot.**
  - `Snapshot.fresh c init sid peers` is a session before it starts. `Snapshot.initial` is the case with `D.init`, `""` and no peers.
  - `Spec.StartFromN` / `Spec.StartFrom` and `Interp.startFrom` start from such a snapshot. `StartN`, `Start` and `start` are their case for `Snapshot.initial`.
  - New theorems `startFrom_sound`, `startFrom_complete`, `startFrom_deterministic`, `startFrom_legal` and `startT_plain_from`. The existing theorems become corollaries.
  - New theorem `Spec.macrostep_legal`.
- **Synchronous `error.communication`.**
  - A snapshot carries `peers`: the targets its system reaches. It is `none` outside a system.
  - In a system, a `<send>` to a target that is not one of the following places `error.communication` on the internal queue at once, and returns no effect:
    - `#_internal`;
    - the session's own address;
    - an active invocation's `#_<invokeid>`;
    - a peer.

  This happens at once because IRP 496 needs the error before a later `<raise>`.
- **`Harel.System.State`.**
  - **State:** sessions (number, parent, invoke id, chart, snapshot, external queue), pending children, timers, a logical clock and a trace of notes.
  - **Primitives:** every change goes through a few guarded primitives.
  - **Effects:** routing of `<send>`; delays as timers; `<cancel>`; SCXML `<invoke>` through a caller's `Host` (resolve the chart, initial store with params); other invoke types through `Host.other`; uninvoke with subtree cancellation; forwarding; `<log>`.
  - **Finished sessions:** the session leaves the tree, and its parent gets `done.invoke.<id>`.
  - **Steps:** the relational `SystemStep` over `Harel.Core.Spec`, and the executable `step` / `run` over `Harel.Core.Interp`.
- **`Harel.System.Theorems`.** The invariants `Good` and `AllLegal`, proved for each primitive, give the following theorems:
  - `step_sound`;
  - `step_legal`;
  - `cancelled_never_delivered`;
  - `doneInvoke_at_most_once`;
  - `no_done_after_cancel`.
- **Tests.** `Tests/System.lean` runs Native charts as systems.

Not in this change:
- Native `<invoke>` param overrides of `<data>`: these come with the IRP run.
- The `conf:` translation and the IRP manifest.

## Capabilities

### New Capabilities

### Modified Capabilities
- `system-layer`:
  - *System State* names the executable step's soundness.
  - *Event Routing* raises `error.communication` synchronously, in the core.
  - *Other Invoke Types* places `error.execution` at the front of the external queue.
- `step-semantics` (added):
  - *Unreachable Targets In A System*.
  - *Legal Sessions In A System*: `startFrom_legal` and `macrostep_legal`.

## Impact

- Core: `Snapshot`, `ExState`, `Step`, `Sound`, `Legal`, `Trace`, `Exec`.
- New: `Harel/System/State.lean`, `Harel/System/Theorems.lean`, `Tests/System.lean`.
- `system-layer` joins `scripts/delivered-capabilities.txt`.
- The differential is unchanged at 356 of 405: outside a system nothing is unreachable.
