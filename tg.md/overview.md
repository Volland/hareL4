# Overview

hareL4 is a pure Lean 4 library of Harel statecharts with W3C SCXML semantics, in which the semantics, the SCXML round trip and users' own chart properties are proven, not only tested.

## What it is for

It lets you write a statechart, or load an existing `.scxml` file, and obtain Lean theorems about it: that it is well formed, that a state is unreachable, that an invariant always holds.

The library also proves things about itself: that its interpreter computes exactly the W3C semantics, that every configuration it reaches is legal, and that SCXML export and import are inverse. It is the planned foundation of vertep's Lean model: vertep-lean will be rebased onto it, see [[decisions#hareL4 is the foundation of vertep-lean]].

## Layers

Ten Lean libraries in one Lake package, each allowed to import only the layers below it; CI enforces the rule.

```mermaid
flowchart BT
    Core["Harel.Core<br/>IR, WellFormed, spec, interpreter"]
    Xml["Harel.Xml<br/>proven XML subset"]
    Termination["Harel.Termination"] --> Core
    Native["Harel.Native<br/>typed expressions"] --> Core
    Tape["Harel.Tape<br/>vertep oracle datamodel"] --> Core
    System["Harel.System<br/>clock, routing, invoke"] --> Core
    Scxml["Harel.Scxml<br/>import, export, scxml_file%"] --> Core
    Scxml --> Xml
    Check["Harel.Check<br/>certificates"] --> Native
    Dsl["Harel.Dsl<br/>statechart syntax"] --> Native
    Conformance["Harel.Conformance<br/>IRP, harel-oracle"] --> System
    Conformance --> Scxml
    Conformance --> Tape
```

## Main design rules

The rules every change must keep; each comes from a decision, and breaking one needs a superseding decision.

1. **SCXML, declaratively specified.** The relational spec formalises the W3C prose, and the Appendix D interpreter is proven sound and complete against it. See [[decisions#The specification formalises the prose]].
2. **Errata are variants.** Where prose and Appendix D differ, the prose is the default, and each difference is a checked `Variant` flag. The variant is part of the chart's identity. See [[decisions#Errata are variants and part of chart identity]].
3. **The core is effect-pure.** One session, one step, effects returned as data; time, routing and child sessions live in `Harel.System`. See [[decisions#Effect-pure core with a separate system layer]].
4. **Datamodels are parametric, pure and total.** Errors become `error.execution`, and `In()` is answered by the core. See [[decisions#Parametric pure datamodel with errors as events]].
5. **Types are optional but sound.** Native runs untyped charts dynamically, and declared types and event payloads come with a soundness theorem. See [[decisions#Dynamic Native datamodel with optional static types]].
6. **Divergence is explicit.** The interpreter takes fuel, and termination certificates remove it for charts that are certified. See [[decisions#Relational spec, verified interpreter and termination certificate]].
7. **Well-formedness travels with the chart.** Public APIs take `WFChart`, and extensions are kept but ignored. See [[decisions#WFChart subtype and three authoring surfaces]].
8. **Text to chart is proven.** A total XML parser and SCXML elaborator, with round-trip theorems and no `partial`. See [[decisions#Proven XML subset parser]].
9. **User properties come from certificates.** A compiled checker emits certificates and kernel-checked verifiers turn them into theorems; `native_decide` is opt-in only. See [[decisions#Certificate-based property checking]].
10. **Three axioms and no dependencies.** Only `propext`, `Quot.sound` and `Classical.choice`; Lean core and `Std` only; no `sorry`. See [[decisions#Lean core and Std only]].
11. **The spec is checked by the build.** Every "SHALL prove" requirement names its theorem, and CI checks that it exists and what it depends on. See [[decisions#Theorem-bound OpenSpec requirements]].
12. **Reference model first.** Clarity over speed; a faster interpreter comes later with a refinement theorem. See [[decisions#Reference model before runtime]].

## Where things are

Requirements are in `openspec/specs/<capability>/spec.md`, listed in [[capabilities]]. Decisions, constraints and terms are in [[decisions]], [[constraints]] and [[glossary]]; milestones are in [[roadmap]].
