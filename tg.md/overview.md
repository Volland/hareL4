# Overview

hareL4 is a pure Lean 4 library of Harel statecharts with W3C SCXML semantics, in which the semantics, the SCXML round trip and users' own chart properties are proven, not only tested.

## What it is for

It lets you write a statechart, or load an existing `.scxml` file, and obtain Lean theorems about it: that it is well formed, that a state is unreachable, that an invariant always holds.

The library also proves things about itself: that its interpreter computes exactly the W3C semantics, that every configuration it reaches is legal, and that SCXML export and import are inverse on well-formed charts. It is the planned foundation of vertep's Lean model: vertep-lean will be rebased onto it, see [[decisions#hareL4 is the foundation of vertep-lean]].

## Layers

Ten Lean libraries in one Lake package, each allowed to import only the layers below it; CI enforces the rule.

```mermaid
flowchart BT
    Core["Harel.Core<br/>IR, WellFormed, DmCodec, spec, interpreter"]
    Xml["Harel.Xml<br/>proven XML subset, WFXml"]
    Termination["Harel.Termination"] --> Core
    Native["Harel.Native<br/>typed expressions"] --> Core
    Tape["Harel.Tape<br/>vertep oracle datamodel"] --> Core
    System["Harel.System<br/>clock, routing, invoke"] --> Core
    Scxml["Harel.Scxml<br/>import, export, scxml_file%"] --> Core
    Scxml --> Xml
    Check["Harel.Check<br/>fuel + bucketed certificates"] --> Native
    Dsl["Harel.Dsl<br/>statechart syntax"] --> Native
    Dsl --> Scxml
    Conformance["Harel.Conformance<br/>IRP, harel-oracle"] --> System
    Conformance --> Scxml
    Conformance --> Tape
```

## Main design rules

The rules every change must keep; each comes from a decision, and breaking one needs a superseding decision.

1. **SCXML, declaratively specified.** The relational spec formalises the W3C prose (factored guard evaluation and DAG-kernel optimal sets), and the Appendix D interpreter is proven sound and complete against it. See [[decisions#The specification formalises the prose]].
2. **Errata are variants.** Where prose and Appendix D differ, the prose is the default, and each difference is an `Erratum` flag proven individually distinguishing. The variant is part of chart identity. See [[decisions#Errata are variants and part of chart identity]].
3. **The core is effect-pure.** One session, one step, effects returned as data; time, routing and child session instances live in `Harel.System`. See [[decisions#Effect-pure core with a separate system layer]].
4. **Datamodels are parametric, pure and total.** Operations thread `Store`, runtime errors become `error.execution`, `Tape` mismatches latch outside `DmError`, `In()` is answered by the core, and `DmCodec` serializes expressions. See [[decisions#Parametric pure datamodel with errors as events]].
5. **Types are optional but sound.** Native unifies runtime absence as `null`, runs untyped charts dynamically, and proves soundness for declared types (`nullable τ`) and event payloads. See [[decisions#Dynamic Native datamodel with optional static types]].
6. **Divergence is explicit.** Interpreter `start` and `macrostep` take fuel, and full-causal-graph termination certificates give fuel-free `startTotal` and `macrostepTotal` on any snapshot. See [[decisions#Relational spec, verified interpreter and termination certificate]].
7. **Well-formedness and canonical `Fin n` travel with the chart.** Public APIs take `WFChart` (`NCName` ids, foreign-only `WFXml` extensions, canonical `Fin n` state sets so equality is `=`). See [[decisions#Canonical Fin n state sets and bucketed certificates]].
8. **Text to chart is proven.** Total XML and SCXML layers with `WFXml` and `LawfulDmCodec` round-trip theorems and no `partial`. See [[decisions#Proven XML subset parser]] and [[decisions#Datamodel text codec in Core]].
9. **User properties come from fuel-carrying bucketed certificates.** A compiled checker emits bucketed invariants or witnesses carrying `fuel`, and kernel-checked `decide` verifiers turn them into theorems with no `Harel.Termination` dependency; `native_decide` is opt-in only. See [[decisions#Certificate-based property checking]].
10. **Three axioms and no dependencies.** Only `propext`, `Quot.sound` and `Classical.choice`; Lean core and `Std` only; no `sorry`. See [[decisions#Lean core and Std only]].
11. **The spec is checked by the build.** Every proof-obligating requirement names its theorem, and CI checks that it exists and what axioms it depends on. See [[decisions#Theorem-bound OpenSpec requirements]].
12. **Reference model first.** Clarity over speed; a faster interpreter comes later with a refinement theorem. See [[decisions#Reference model before runtime]].

## Where things are

Requirements are in `openspec/specs/<capability>/spec.md`, listed in [[capabilities]]. Decisions, constraints and terms are in [[decisions]], [[constraints]] and [[glossary]]; milestones are in [[roadmap]].
