---
type: Decision
status: accepted
date: 2026-12-08
owner: Volodymyr Pavlyshyn
---
# Decisions

Architecture decisions for hareL4, a pure Lean 4 library of provable Harel statecharts with W3C SCXML semantics, taken in the design interview of 2026-12-08.

## hareL4 is the foundation of vertep-lean

hareL4 is a new, general statechart library designed fresh. vertep-lean will be rebased onto it, keeping only vertep-specific models (agents, custody, journal, RDF).

- motivated_by:: [[constraints#vertep journals must replay]] {weight: secondary, since: "2026-12-08"}
- part_of:: [[capabilities#Chart model]]

<option id="foundation" outcome="chosen">

A new foundation with no Rust mirror, no RDF and no tape in its IR; vertep-lean's existing proofs are used as a map of the lemmas needed, not copied.

</option>

<option id="clean-room" outcome="rejected">

A clean-room library beside vertep-lean with no future dependency: the two would drift, and the proofs would be written twice.

</option>

<option id="extract" outcome="rejected">

Extract `IR`, `WellFormed`, `Step` and `Select` from vertep-lean as they are: the IR is shaped by matching Rust field for field and by `Expr := String`, which a general typed library should not inherit.

</option>

Migrating vertep-lean is a real goal (milestone M6), so every semantic choice must be able to reproduce vertep's behaviour.

## SCXML semantics with a factored selection policy

The proven core implements W3C SCXML semantics only. The priority order that resolves conflicting transitions is a parameter, so STATEMATE or UML run-to-completion can be added later.

- motivated_by:: [[constraints#W3C SCXML Recommendation]] {weight: primary, since: "2026-12-08"}
- motivated_by:: [[decisions#hareL4 is the foundation of vertep-lean]] {weight: secondary, note: "vertep needs SCXML exactly"}
- part_of:: [[capabilities#Step semantics]]

<option id="scxml-only" outcome="chosen">

SCXML only, with the selection policy factored into `Variant`.

</option>

<option id="parametric" outcome="deferred">

A fully parametric big-step semantics with STATEMATE, UML-RTC and SCXML as instances: every theorem gets harder to state and prove.

</option>

<option id="statemate" outcome="rejected">

STATEMATE only: Harel's original, but it does not match vertep or the W3C conformance suite.

</option>

## Parametric pure datamodel with errors as events

Charts are generic over a `Datamodel` whose operations are pure, total and return `Except`. A datamodel error becomes the `error.execution` event, and effects are returned as data, never performed.

- motivated_by:: [[constraints#W3C SCXML Recommendation]] {weight: primary, since: "2026-12-08", note: "SCXML 5.10 error events"}
- part_of:: [[capabilities#Datamodel]]

<option id="parametric-dm" outcome="chosen">

`Chart D` over a `Datamodel` with the instances Null, Native (typed deep embedding) and Tape (opaque strings answered from a recorded tape, as in vertep). Structural theorems are proven once for every `D`.

</option>

<option id="shallow" outcome="rejected">

Guards and actions as Lean functions: easy proofs, but charts cannot be inspected, serialised or imported from SCXML.

</option>

<option id="deep-only" outcome="rejected">

Only hareL4's own expression language: ECMAScript and CEL charts from vertep could not run.

</option>

## Relational spec, verified interpreter and termination certificate

Semantics is defined twice: as inductive relations, and as a fuel-bounded interpreter proven sound and complete against them. A decidable certificate proves termination for a class of charts.

- motivated_by:: [[constraints#Macrosteps can diverge]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#Step semantics]]
- part_of:: [[capabilities#Termination]]

<option id="fuel-only" outcome="rejected">

Fuel only, as in vertep-lean: theorems would be about an algorithm, not a specification.

</option>

<option id="spec-interp-cert" outcome="chosen">

A relational specification, a sound and complete interpreter, and a termination certificate (first for charts whose eventless and raise graph is acyclic) with a fuel-free `macrostepTotal`.

</option>

## SCXML import and export with a proven round trip

hareL4 imports SCXML documents and exports charts back to SCXML, and proves `parse (print c) = c` for well-formed charts. The opposite direction is a normalisation and is tested on corpora.

- motivated_by:: [[constraints#W3C SCXML Recommendation]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#SCXML format]]

<option id="import-only" outcome="rejected">

Import only: charts verified in Lean could not be handed to vertep or other engines.

</option>

<option id="roundtrip" outcome="chosen">

Import, export and the proven round trip, which also makes `scxml_file%` charts first-class Lean constants.

</option>

## Proven XML subset parser

The XML layer is a total parser and printer for the subset of XML 1.0 with namespaces that SCXML uses, with `parseXml (printXml t) = some t` proven in v1. DOCTYPE and custom entities are rejected.

- motivated_by:: [[constraints#No XML parser in Lean core]] {weight: primary, since: "2026-12-08"}
- motivated_by:: [[constraints#Partial definitions are opaque to proofs]] {weight: primary}
- motivated_by:: [[constraints#XML 1.0 and Namespaces]] {weight: secondary}
- part_of:: [[capabilities#XML]]

<option id="proven-xml" outcome="chosen">

A proven XML subset parser, so the whole path from SCXML text to chart is proven.

</option>

<option id="tested-xml" outcome="rejected">

A total but unproven lexer tested on corpora: the lexer would stay in the trusted base.

</option>

<option id="third-party-xml" outcome="rejected">

A third-party Lean XML package: none is known to be total and maintained, and it would break the dependency policy.

</option>

## Effect-pure core with a separate system layer

`Harel.Core` describes one session and returns effects. `Harel.System` adds the logical clock, timers, routing and `<invoke type="scxml">` child sessions on top.

- motivated_by:: [[decisions#hareL4 is the foundation of vertep-lean]] {weight: primary, since: "2026-12-08", note: "vertep's Rust step is effect-pure and its runtime owns timers"}
- part_of:: [[capabilities#System layer]]

<option id="effects-only" outcome="rejected">

Effects only, with no system layer: the IRP tests that use delays and invoke could not run in Lean.

</option>

<option id="core-plus-system" outcome="chosen">

An effect-pure core plus a separate system layer, with theorems such as "a cancelled send is never delivered" stated there.

</option>

<option id="monolithic" outcome="rejected">

Time and session trees inside the core step: every core theorem would quantify over them, and vertep-lean could not use the core as its oracle without a projection layer.

</option>

## Conformance by native IRP and vertep differential

Conformance is shown twice: the W3C IRP suite runs natively in Lean through the Native datamodel, and hareL4 agrees trace by trace with vertep's Rust core through the Tape datamodel.

- motivated_by:: [[constraints#W3C IRP test suite]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#Conformance]]

The Native language must express every `conf:` construct of the mandatory IRP tests, which closes its requirements.

## Dynamic Native datamodel with optional static types

Native is dynamically typed at run time. Charts may declare types for data items and event payloads, and a decidable checker with a soundness theorem rules out type errors in well-typed charts.

- motivated_by:: [[decisions#Parametric pure datamodel with errors as events]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#Native datamodel]]

<option id="dynamic" outcome="rejected">

Dynamic only: no type theorems, and vertep's `TypedStepSoundness` hook stays unfilled.

</option>

<option id="optional-static" outcome="chosen">

Dynamic semantics, an optional static system with typed event payloads, and soundness, so untyped imported charts still run.

</option>

<option id="intrinsic" outcome="rejected">

Intrinsically typed `Expr Γ τ`: SCXML import would have to type-check before producing anything.

</option>

## Certificate-based property checking

Users prove properties of their own charts with a checker that runs compiled and emits a certificate (inductive invariant or witness) that a kernel-checked verifier turns into a theorem.

- motivated_by:: [[constraints#Native decide adds an axiom]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#Property checking]]

<option id="certificates" outcome="chosen">

Certificates checked by `decide`, keeping the three allowed axioms and scaling beyond raw kernel evaluation.

</option>

<option id="native-decide" outcome="deferred">

`native_decide`: offered only as an explicit opt-in tier whose extra axiom shows in `#print axioms`.

</option>

<option id="ltl" outcome="rejected">

Full LTL or CTL with a verified automata checker: a research project, deferred until the finite properties are in use.

</option>

## WFChart subtype and three authoring surfaces

Public APIs take `WFChart`, a subtype carrying `WellFormed`, compiled to `Fin n` tables. Charts are written as structure literals, as SCXML files via `scxml_file%`, or in a `statechart` DSL.

- part_of:: [[capabilities#Chart model]]
- part_of:: [[capabilities#Authoring]]

The surfaces are built in that order: literals come free, `scxml_file%` reuses the proven parser, and the DSL is polish.

## Lean core and Std only

hareL4 depends on nothing but the Lean toolchain's core library and `Std`, and tracks the latest stable toolchain. A Mathlib bridge, if written, is a separate package downstream.

- motivated_by:: [[constraints#vertep-lean builds without Mathlib]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#Verification hygiene]]

<option id="mathlib" outcome="rejected">

Mathlib: `Finset`, `Relation` and stronger automation, at the cost of a multi-gigabyte dependency and lock-step toolchain bumps forced on vertep-lean.

</option>

<option id="batteries" outcome="rejected">

Batteries: a modest gain in list lemmas for one more dependency.

</option>

## One package with layered libraries

hareL4 is one Lake package with ten `lean_lib` targets under the root namespace `Harel`, licensed MIT OR Apache-2.0, with CI enforcing which library may import which.

- part_of:: [[capabilities#Verification hygiene]]

Lake builds only what is imported, so separate packages would buy little.

## vertep differential before native IRP

Milestones run M0 core, M1 XML and SCXML, M2 Tape and vertep differential, M3 Native, system and IRP, M4 types, M5 termination and checking, M6 DSL and vertep rebase.

- motivated_by:: [[decisions#Conformance by native IRP and vertep differential]] {weight: primary, since: "2026-12-08"}

vertep's Rust core already passes the IRP suite, so comparing against it in M2 catches mistakes in the M0 semantics before the Native datamodel and system layer exist.

## Extensions preserved and enabled events specified

IR nodes keep foreign-namespace attributes and elements, which the semantics ignores, and `enabledEvents` is specified relative to a payload predicate, defaulting to "for some payload".

- motivated_by:: [[decisions#hareL4 is the foundation of vertep-lean]] {weight: primary, since: "2026-12-08", note: "vt:decide and decider safety"}
- part_of:: [[capabilities#Chart model]]
- part_of:: [[capabilities#Step semantics]]

<option id="choice-points" outcome="rejected">

Making vertep's decide states a hareL4 concept: it would pull a product's semantics into a general library.

</option>

## The specification formalises the prose

The relational specification states W3C SCXML's normative prose declaratively, and the interpreter implements Appendix D. Soundness and completeness then prove that Appendix D implements the prose.

- motivated_by:: [[constraints#Appendix D is informative]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#Step semantics]]

<option id="spec-is-appendix-d" outcome="rejected">

The specification restates Appendix D as relations: the interpreter would only be proven equal to the algorithm, inheriting its errors.

</option>

Where prose and Appendix D disagree, the prose is followed by default.

## Errata are variants and part of chart identity

Each prose and Appendix D disagreement is a `Variant` flag with a counterexample chart and a theorem. `Variant.prose` is the default, vertep uses `Variant.appendixD`, and `harel:variant` is part of the chart.

- motivated_by:: [[constraints#vertep journals must replay]] {weight: primary, since: "2026-12-08"}
- motivated_by:: [[decisions#The specification formalises the prose]] {weight: primary}
- part_of:: [[capabilities#Step semantics]]
- part_of:: [[capabilities#SCXML format]]

<option id="vertep-bug" outcome="rejected">

Treat every divergence as a vertep bug: existing journals would stop replaying to the same states.

</option>

A document without `harel:variant` imports as `prose`, so vertep must write `appendixD` explicitly until it moves a chart.

## Reference model before runtime

hareL4 v1 is a reference model: `List` data, clarity over speed. A faster `Array` and bitset interpreter comes later with a refinement theorem, first to speed up the property checker.

- part_of:: [[capabilities#Step semantics]]

Production execution stays with vertep's Rust core.

## Theorem-bound OpenSpec requirements

Requirements live in OpenSpec and decisions in tg.md, as in vertep. Every "SHALL prove" requirement names its Lean theorem, and CI fails if a theorem is missing or uses an axiom beyond the three allowed.

- motivated_by:: [[constraints#Native decide adds an axiom]] {weight: secondary, since: "2026-12-08"}
- part_of:: [[capabilities#Verification hygiene]]

This replaces ADR 0001 (MADR records in `docs/adr/`), which is marked superseded. The format is a line `Theorem: ` followed by the fully qualified name in backticks; `openspec/config.yaml` carries the rule for every new spec.
