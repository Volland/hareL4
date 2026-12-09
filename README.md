<p align="center">
  <a href="https://volland.github.io/hareL4/"><img src="site/assets/logo.svg" alt="hareL4" width="140"></a>
</p>

<h1 align="center">hareL4</h1>

<p align="center">
  <b>Harel statecharts you can prove things about.</b><br>
  A pure Lean 4 library with W3C SCXML semantics, a verified interpreter, a proven SCXML round trip,<br>
  and kernel-checked certificates for properties of your own charts.
</p>

<p align="center">
  <a href="https://volland.github.io/hareL4/"><b>Website</b></a> ·
  <a href="tg.md/overview.md">Overview</a> ·
  <a href="tg.md/decisions.md">Decisions</a> ·
  <a href="openspec/specs">Specs</a> ·
  <a href="tg.md/roadmap.md">Roadmap</a>
</p>

<p align="center">
  <img src="https://img.shields.io/badge/status-design-orange.svg" alt="status: design">
  <img src="https://img.shields.io/badge/Lean-4-blue.svg" alt="Lean 4">
  <img src="https://img.shields.io/badge/axioms-propext%20%C2%B7%20Quot.sound%20%C2%B7%20Classical.choice-6366f1.svg" alt="axioms">
  <a href="#license"><img src="https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue.svg" alt="license"></a>
</p>

---

> **Status: design.** The specification and architecture decisions are written and reviewed. No Lean code is published yet; milestone M0 (the core semantics) is next. The Lean in this README shows the intended API.

## Why

Statecharts are the right tool for long-lived behaviour: orders, devices, workflows, protocols and AI agents that must stay inside a policy. They are usually tested and seldom proven. Even the standard that most engines follow, W3C SCXML, describes its semantics twice: once in normative prose and once as an informative algorithm in Appendix D, and the two disagree on some edge cases.

hareL4 makes the semantics itself an object of proof:

- **A declarative specification** of SCXML, written from the W3C prose as inductive relations.
- **An executable interpreter** that follows Appendix D, proven **sound and complete** against that specification.
- **Structural theorems**: every reachable configuration is legal, the selected transitions are enabled, conflict-free and optimal, and a step is deterministic.
- **Errata as checked artefacts**: each place where the prose and Appendix D differ is a named semantic switch with a counterexample chart and a theorem. You choose the variant your chart runs under, and it is part of the chart.
- **A proven path from text to chart**: a total XML parser (`WFXml`) and SCXML importer (`LawfulDmCodec`), with `parse (print c) = ok c`.
- **Theorems about your chart**: a checker emits a certificate, and a verifier the Lean kernel runs turns it into a theorem with no axiom beyond the standard three.

## What it will look like

```lean
import Harel

-- An existing SCXML file becomes a Lean constant, checked well formed at compile time.
def order : WFChart Native := scxml_file% "order.scxml"

-- A property of that chart, established by a kernel-checked certificate.
theorem paid_only_after_payment :
    Unreachable order (inState "paid" ∧ total ≤ 0) := by
  harel_check
```

Charts can also be written as Lean structure literals or in a `statechart` syntax with typed data and typed event payloads, and exported back to SCXML for any conforming engine.

```lean
import Harel.Dsl

statechart order where
  event pay : {amount : Int}
  data total : Int := 0
  state idle where
    on pay [_event.data.amount > 0] / total := total + _event.data.amount → paid
  final paid

-- Declared with the chart, checked by the kernel:
example : ChartOk order.sig order := order.typed      -- it type-checks
example := order.roundTrip                            -- parse (print order.val) = .ok order.val
```

An error is reported at the element it concerns: an undeclared target at the target, an ill-typed guard at the guard. `wf! { states := … }` turns a structure literal into a `WFChart`, and its error names the rule that fails.

## Design rules

The rules every change keeps. Each comes from a recorded decision in [`tg.md/decisions.md`](tg.md/decisions.md).

1. **SCXML, declaratively specified.** The relational spec formalises the W3C prose; the Appendix D interpreter is proven sound and complete against it.
2. **Errata are variants.** The prose is the default; each disagreement with Appendix D is a checked switch, and the variant is part of chart identity (`harel:variant`).
3. **The core is effect-pure.** One session, one step, effects returned as data; time, routing and child sessions live in a separate system layer.
4. **Datamodels are parametric, pure and total.** Errors become `error.execution`; `In()` is answered by the core. Null, Native (typed) and Tape (recorded answers) ship.
5. **Types are optional but sound.** Untyped charts run dynamically; declared data and event types come with a soundness theorem.
6. **Divergence is explicit.** Interpreter `start` and `macrostep` take fuel; full-causal termination certificates remove it for certified charts.
7. **Well-formedness travels with the chart.** Public APIs take `WFChart` (`NCName` ids, canonical `Fin n` state sets); foreign-namespace extensions are kept and ignored.
8. **Text to chart is proven.** `WFXml` and `LawfulDmCodec` round-trip theorems; no `partial` in the XML or SCXML layers.
9. **User properties come from certificates.** Fuel-carrying bucketed certificates verify in the kernel; `native_decide` is opt-in and never in the core.
10. **Three axioms, no dependencies.** `propext`, `Quot.sound`, `Classical.choice`; Lean core and `Std` only; no `sorry`.
11. **The spec is checked by the build.** Every "SHALL prove" requirement names its theorem; CI checks it exists and which axioms it uses.
12. **Reference model first.** Clarity over speed; a faster interpreter comes later with a refinement theorem.

## Architecture

One Lake package, ten libraries, each importing only the layers below it.

```mermaid
flowchart BT
    Core["Harel.Core<br/>IR · WellFormed · spec · interpreter"]
    Xml["Harel.Xml<br/>proven XML subset"]
    Termination["Harel.Termination"] --> Core
    Native["Harel.Native<br/>typed expressions"] --> Core
    Tape["Harel.Tape<br/>recorded answers"] --> Core
    System["Harel.System<br/>clock · routing · invoke"] --> Core
    Scxml["Harel.Scxml<br/>import · export · scxml_file%"] --> Core
    Scxml --> Xml
    Check["Harel.Check<br/>certificates"] --> Native
    Dsl["Harel.Dsl<br/>statechart syntax"] --> Native
    Dsl --> Scxml
    Conformance["Harel.Conformance<br/>W3C IRP · harel-oracle"] --> System
    Conformance --> Scxml
    Conformance --> Tape
```

## Roadmap

| Milestone | Delivers | Exit criterion |
| --- | --- | --- |
| **M0** Core | IR, `WellFormed`, relational spec, variants, interpreter | soundness, completeness, legality, selection, determinism proven |
| **M1** XML and SCXML | proven XML subset, SCXML import/export, `scxml_file%` | `parse (print c) = ok c` proven |
| **M2** Tape and differential | recorded-answer datamodel, `harel-oracle` | agreement with [vertep](https://github.com/Volland/vertep)'s Rust core on its trace corpus |
| **M3** Native, system, IRP | expression language, timers, invoke, test runner | every applicable mandatory W3C IRP test passes in Lean |
| **M4** Types | static types, typed event payloads | type soundness proven |
| **M5** Termination and checking | termination certificates, property checker | kernel-checked invariants on example charts |
| **M6** DSL and vertep rebase | `statechart` syntax | vertep's Lean model built on hareL4 |

## Relation to vertep

[vertep](https://github.com/Volland/vertep) is a Rust family of crates for durable SCXML actors and AI agents bounded by statecharts, with a Lean model used as a differential oracle. hareL4 is designed as the general, proven foundation that vertep's Lean model will be rebased onto: it keeps vertep's `vt:` extensions, answers the "which events are enabled now" question vertep's deciders rely on, and runs vertep's recorded traces through its Tape datamodel.

## Repository layout

| Path | What is there |
| --- | --- |
| [`openspec/specs/`](openspec/specs) | 12 capabilities, 70 requirements, 46 named Lean theorems across every proof obligation |
| [`tg.md/`](tg.md) | overview, decisions, constraints, glossary, capabilities and roadmap as a typed graph (`tg check`) |
| [`site/`](site) | the static website, published to GitHub Pages |
| `Harel/` | the Lean library (from M0) |

## Contributing

The design is open for review now: issues on the specs and decisions are the most useful contribution. Proposals follow the OpenSpec workflow in [`openspec/config.yaml`](openspec/config.yaml); a change that breaks a design rule must propose a superseding decision.

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT) at your option.
