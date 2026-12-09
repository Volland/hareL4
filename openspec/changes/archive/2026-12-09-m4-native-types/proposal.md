# Proposal

## Why

M4's exit criterion is that the soundness theorems of the Native type system are proven, stated so that they fill vertep-lean's `TypedStepSoundness` hook ([[roadmap#M4 Native types]]). The `native-datamodel` capability already names the requirements. This change delivers them, and gives the core a generic way to prove macrostep invariants.

Design rules touched (from `openspec/config.yaml`): core and Std only; total functions; no `sorry`.

## What Changes

- **`Harel.Core.Invariant`.** A generic framework for invariants of sessions.
  - `Invariant D` is a predicate on the event being processed, the store, the internal queue and the effects.
  - `Preserves c I Good` lists what every piece of a chart must do: its blocks, transition conditions and bodies, `<data>`, `done.state`, `<invoke>` and `<donedata>`.
  - `Spec.macrostep_preserves` lifts these obligations to a whole macrostep, and `Spec.macrostep_preserves_interp` lifts them to a macrostep the interpreter computes.
- **Fault classification.** The Native evaluator now reports a `Fault`. Faults come in two kinds:
  - **Type faults** are values of the wrong type, a non-Boolean condition or a read-only location. Their message starts with `type error: `.
  - **Value faults** are faults no static type rules out: division by zero, an index out of range, or a data item not declared yet. With late binding, an item is undeclared until its state is entered.
- **`Harel.Native.Types`.**
  - The types are `never`, `null`, `bool`, `int`, `str`, list, record, nullable and `any`.
  - `Ty.admits` decides whether a value has a type. `Ty.sub` is subtyping and is proven sound. `join` and `joinAll` give upper bounds.
- **`Harel.Native.Typing`.**
  - `infer` types expressions. `_event.data` is typed by a type the caller supplies.
  - Locations are typed for reading and for assignment.
  - `eval_sound`: a well-typed expression evaluated in a typed store returns a value of its type or fails with a value fault. Reading and assigning locations have the same property.
- **`Harel.Native.Check`.**
  - `Sig` declares the types of data items and the payload types of event descriptors.
  - Typing rules cover actions, transitions, `<data>`, `<invoke>` and `<donedata>`. A transition's `_event.data` takes the joined signatures of its descriptors.
  - `ChartOk` is the typing judgement of a chart. `check` decides it (`Typing.check_iff`).
- **`Harel.Native.Soundness`.**
  - `exec_sound` proves soundness of executable content.
  - `preserves` proves that a well-typed chart meets every obligation of `Preserves` for `SessionTyped`.
  - `macrostep_sound`, `macrostep_sound_interp`, `store_preserved` and `events_conform` follow from it.
- **Core.** `historyBody` is empty for a state that is not a history state. The plan only uses it for history states, so behaviour does not change.
- **Tests.** `Tests/Typing.lean` covers the checker, typed payloads, wrong payloads, and a run of a well-typed chart.
