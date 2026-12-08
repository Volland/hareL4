---
type: Capability
status: draft
openspec: [chart-model, step-semantics, termination, datamodel, native-datamodel, system-layer, xml, scxml-format, property-checking, authoring, conformance, verification-hygiene]
---
# Capabilities

Every hareL4 capability, the Lean library that owns it, the milestone that delivers it, and its OpenSpec spec under `openspec/specs/<name>/`.

## Chart model

The chart IR generic over a datamodel, extensions, `WellFormed` with its proven decider, and `WFChart` with compiled tables. Library `Harel.Core`, milestone [[roadmap#M0 Core]]. OpenSpec: `chart-model`.

## Step semantics

The relational specification, the variants and errata, the verified interpreter, legality, selection, determinism and enabled events. Library `Harel.Core`, milestone [[roadmap#M0 Core]]. OpenSpec: `step-semantics`.

## Termination

The termination certificate and the fuel-free macrostep for certified charts. Library `Harel.Termination`, milestone [[roadmap#M5 Termination and checking]]. OpenSpec: `termination`.

## Datamodel

The datamodel interface, errors as events, `In()` in the core, and the Null and Tape datamodels. Libraries `Harel.Core` and `Harel.Tape`, milestones [[roadmap#M0 Core]] and [[roadmap#M2 Tape and vertep differential]]. OpenSpec: `datamodel`.

## Native datamodel

hareL4's own expression language, IRP vocabulary coverage, static types, typed event payloads and soundness. Library `Harel.Native`, milestones [[roadmap#M3 Native, system and IRP]] and [[roadmap#M4 Types]]. OpenSpec: `native-datamodel`.

## System layer

Logical clock, timers, routing, cancel and `<invoke type="scxml">` child sessions. Library `Harel.System`, milestone [[roadmap#M3 Native, system and IRP]]. OpenSpec: `system-layer`.

## XML

The total, proven parser and printer for the XML subset SCXML uses. Library `Harel.Xml`, milestone [[roadmap#M1 XML and SCXML]]. OpenSpec: `xml`.

## SCXML format

SCXML import and export, the variant attribute, the proven round trip and `scxml_file%`. Library `Harel.Scxml`, milestone [[roadmap#M1 XML and SCXML]]. OpenSpec: `scxml-format`.

## Property checking

The property language, the finite-state checker and kernel-checked certificate verifiers. Library `Harel.Check`, milestone [[roadmap#M5 Termination and checking]]. OpenSpec: `property-checking`.

## Authoring

Structure literals with `wf!` and the `statechart` DSL. Library `Harel.Dsl`, milestone [[roadmap#M6 DSL and vertep rebase]]. OpenSpec: `authoring`.

## Conformance

The native IRP run with its manifest, the `harel-oracle` differential tool and the vertep migration gate. Library `Harel.Conformance`, milestones [[roadmap#M2 Tape and vertep differential]] and [[roadmap#M3 Native, system and IRP]]. OpenSpec: `conformance`.

## Verification hygiene

Theorem-bound requirements, axiom and sorry checks, dependency and toolchain policy, layering and licence. All libraries, from [[roadmap#M0 Core]]. OpenSpec: `verification-hygiene`.
