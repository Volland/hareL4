---
type: Decision
status: accepted
date: 2026-12-08
owner: Volodymyr Pavlyshyn
specs: ["adr:0001"]
---
# Decisions

Architecture decisions for hareL4, a pure Lean 4 library of provable Harel statecharts with W3C SCXML semantics, taken and hardened on 2026-12-08.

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

SCXML only, with the selection policy factored into `Variant` and optimal sets defined declaratively as the unique DAG kernel over enabled transitions.

</option>

<option id="parametric" outcome="deferred">

A fully parametric big-step semantics with STATEMATE, UML-RTC and SCXML as instances: every theorem gets harder to state and prove.

</option>

<option id="statemate" outcome="rejected">

STATEMATE only: Harel's original, but it does not match vertep or the W3C conformance suite.

</option>

## Parametric pure datamodel with errors as events

Charts are generic over a `Datamodel` whose operations are pure, total, thread `Store`, and return `Except DmError` with the next store. Runtime errors become `error.execution`, while `Tape` mismatches latch in `Tape.Store` outside `DmError`.

- motivated_by:: [[constraints#W3C SCXML Recommendation]] {weight: primary, since: "2026-12-08", note: "SCXML 5.10 error events"}
- part_of:: [[capabilities#Datamodel]]

<option id="parametric-dm" outcome="chosen">

`Chart D` over a `Store`-threading `Datamodel` with `ReadOnlyCond` for pure-guard instances (`Null`, `Native`) and fault latching in `Tape.Store` so oracle mismatches are never swallowed as SCXML `error.execution`.

</option>

<option id="shallow" outcome="rejected">

Guards and actions as Lean functions: easy proofs, but charts cannot be inspected, serialised or imported from SCXML.

</option>

<option id="deep-only" outcome="rejected">

Only hareL4's own expression language: ECMAScript and CEL charts from vertep could not run.

</option>

## Relational spec, verified interpreter and termination certificate

Semantics is defined as inductive relations (with ordered guard evaluation factored from DAG-kernel optimal sets) and as a fuel-bounded interpreter (`start` and `macrostep`) proven sound and complete, plus full-causal termination certificates.

- motivated_by:: [[constraints#Macrosteps can diverge]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#Step semantics]]
- part_of:: [[capabilities#Termination]]

<option id="fuel-only" outcome="rejected">

Fuel only, as in vertep-lean: theorems would be about an algorithm, not a specification.

</option>

<option id="spec-interp-cert" outcome="chosen">

A relational specification, a sound and complete fuel-taking interpreter (`start` and `macrostep`), and a full-internal-causal-graph certificate providing `startTotal` and `macrostepTotal` on arbitrary snapshots.

</option>

## SCXML import and export with a proven round trip

hareL4 imports SCXML documents and exports charts back to SCXML, proving `parse (print c) = ok c` for well-formed charts (`NCName` ids, foreign-only `WFXml` extensions) over any `LawfulDmCodec`. Document normalisation is tested on corpora.

- motivated_by:: [[constraints#W3C SCXML Recommendation]] {weight: primary, since: "2026-12-08"}
- motivated_by:: [[constraints#XML 1.0 and Namespaces]] {weight: secondary}
- part_of:: [[capabilities#SCXML format]]

<option id="import-only" outcome="rejected">

Import only: charts verified in Lean could not be handed to vertep or other engines.

</option>

<option id="roundtrip" outcome="chosen">

Import, export and the proven round trip over `WFChart D` and `LawfulDmCodec D`, which also makes `scxml_file%` charts first-class Lean constants.

</option>

## Proven XML subset parser

The XML layer is a total parser and printer for the SCXML subset of XML 1.0 with namespaces, defining decidable `WFXml` and proving `parse (print t) = .ok t` for all `WFXml` trees. DOCTYPE and custom entities are rejected.

- motivated_by:: [[constraints#No XML parser in Lean core]] {weight: primary, since: "2026-12-08"}
- motivated_by:: [[constraints#Partial definitions are opaque to proofs]] {weight: primary}
- motivated_by:: [[constraints#XML 1.0 and Namespaces]] {weight: secondary}
- part_of:: [[capabilities#XML]]

<option id="proven-xml" outcome="chosen">

A proven XML subset parser with an explicit decidable `WFXml` normal-form domain (`wfXml_iff`, `parse_wf`, `parse_print`), so the path from SCXML text to chart is proven and mathematically sound.

</option>

<option id="tested-xml" outcome="rejected">

A total but unproven lexer tested on corpora: the lexer would stay in the trusted base.

</option>

<option id="third-party-xml" outcome="rejected">

A third-party Lean XML package: none is known to be total and maintained, and it would break the dependency policy.

</option>

## Effect-pure core with a separate system layer

`Harel.Core` describes one session (including monotonic id generation and final `donedata`) and returns effects. `Harel.System` adds the logical clock, timers, routing and per-instance `<invoke type="scxml">` child sessions on top.

- motivated_by:: [[decisions#hareL4 is the foundation of vertep-lean]] {weight: primary, since: "2026-12-08", note: "vertep's Rust step is effect-pure and its runtime owns timers"}
- part_of:: [[capabilities#System layer]]

<option id="effects-only" outcome="rejected">

Effects only, with no system layer: the IRP tests that use delays and invoke could not run in Lean.

</option>

<option id="core-plus-system" outcome="chosen">

An effect-pure core plus a separate system layer (relational `SystemStep` for theorems and fuel-bounded runner for execution), with cancel and per-child-session `done.invoke` theorems stated there.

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

Native is dynamically typed at run time with 6 value constructors (`null` unifies runtime absence). Charts may declare static types (including `nullable τ`) for data and events, with a decidable checker and soundness theorem.

- motivated_by:: [[decisions#Parametric pure datamodel with errors as events]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#Native datamodel]]

<option id="dynamic" outcome="rejected">

Dynamic only: no type theorems, and vertep's `TypedStepSoundness` hook stays unfilled.

</option>

<option id="optional-static" outcome="chosen">

Dynamic 6-constructor `Value` semantics (`null` as sole absence representation), an optional static type system (`nullable τ`, typed event payloads), and soundness, cutting evaluator/soundness case splits while running untyped charts.

</option>

<option id="intrinsic" outcome="rejected">

Intrinsically typed `Expr Γ τ`: SCXML import would have to type-check before producing anything.

</option>

## Certificate-based property checking

Users prove chart properties with a compiled checker emitting fuel-carrying bucketed certificates (invariants or witnesses) that a kernel-checked `decide` verifier turns into a theorem without importing `Harel.Termination`.

- motivated_by:: [[constraints#Native decide adds an axiom]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#Property checking]]

<option id="certificates" outcome="chosen">

Fuel-carrying bucketed certificates checked by `decide`, keeping the three allowed axioms, supporting data-bounded loops, and scaling past quadratic list scans in the Lean kernel.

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
- part_of:: [[capabilities#Conformance]]

vertep's Rust core already passes the IRP suite, so comparing against it in M2 catches mistakes in the M0 semantics before the Native datamodel and system layer exist.

## Extensions preserved and enabled events specified

IR nodes keep foreign-namespace attributes and elements (ignored by core semantics), and computable enabled-event queries split into descriptor `candidateEvents`, finite-list `enabledEvents`, and single-payload `enabledEventsExact`.

- motivated_by:: [[decisions#hareL4 is the foundation of vertep-lean]] {weight: primary, since: "2026-12-08", note: "vt:decide and decider safety"}
- motivated_by:: [[constraints#Existential guard satisfiability is undecidable]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#Chart model]]
- part_of:: [[capabilities#Step semantics]]

<option id="computable-three-tier" outcome="chosen">

Three computable queries (`candidateEvents` for any `D`, `enabledEvents` over finite candidate payload lists, and `enabledEventsExact` for one payload), avoiding undecidable unconstrained existential guard solving.

</option>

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

Each prose and Appendix D disagreement is an `Erratum` constructor with a counterexample chart and a single-flag toggle theorem. `Variant.prose` is default, vertep uses `Variant.appendixD`, and `harel:variant` travels with the chart.

- motivated_by:: [[constraints#vertep journals must replay]] {weight: primary, since: "2026-12-08"}
- motivated_by:: [[decisions#The specification formalises the prose]] {weight: primary}
- part_of:: [[capabilities#Step semantics]]
- part_of:: [[capabilities#SCXML format]]

<option id="vertep-bug" outcome="rejected">

Treat every divergence as a vertep bug: existing journals would stop replaying to the same states.

</option>

A document without `harel:variant` imports as `prose`, so vertep must write `appendixD` explicitly until it moves a chart.

## Reference model before runtime

hareL4 v1 is a reference model: simple `Std` data, clarity over speed. A faster `Array` and bitset interpreter comes later with a refinement theorem, first to speed up the property checker.

- part_of:: [[capabilities#Step semantics]]

Production execution stays with vertep's Rust core.

## Theorem-bound OpenSpec requirements

Requirements live in OpenSpec and decisions in tg.md, as in vertep. Every proof-obligating requirement names its Lean theorem, and CI fails if a theorem is missing or uses an axiom beyond the three allowed.

- motivated_by:: [[constraints#Native decide adds an axiom]] {weight: secondary, since: "2026-12-08"}
- part_of:: [[capabilities#Verification hygiene]]

This replaces ADR 0001 (MADR records in `docs/adr/`), which is marked superseded. The format is a line `Theorem: ` followed by the fully qualified name in backticks; `openspec/config.yaml` carries the rule for every new spec.

## Canonical Fin n state sets and bucketed certificates

`Snapshot` represents active and history state sets in canonical `Fin n` order so set equality is propositional `=`, and `Harel.Check` indexes invariant snapshots into canonical buckets for sublinear kernel `decide` lookup.

- motivated_by:: [[constraints#vertep-lean builds without Mathlib]] {weight: primary, since: "2026-12-08", note: "No Mathlib Finset"}
- motivated_by:: [[constraints#Native decide adds an axiom]] {weight: primary, since: "2026-12-08", note: "Kernel WHNF reduction budget"}
- amends:: [[decisions#WFChart subtype and three authoring surfaces]] {since: "2026-12-08", note: "Extends Fin n compilation to Snapshot state sets"}
- amends:: [[decisions#Certificate-based property checking]] {since: "2026-12-08", note: "Bucketed invariant lookup"}
- part_of:: [[capabilities#Chart model]]
- part_of:: [[capabilities#Property checking]]

<option id="canonical-fin-buckets" outcome="chosen">

Canonical sorted `Fin n` lists (or bitsets) for configurations plus bucketed certificate lookup (`lookup s = true → s ∈ allSnapshots`), giving extensional `=` without `Quot` and avoiding `O(|I|^2)` kernel scans.

</option>

<option id="unsorted-string-lists" outcome="rejected">

Unsorted `List StateId` in `Snapshot` and flat `List Snapshot` in certificates: forces `List.Perm` setoids across determinism proofs and times out Lean's kernel reducer past ~150 states.

</option>

<consequence kind="good">

`s₁ = s₂` in `macrostep_deterministic` and certificate lookup in `Harel.Check` use plain equality `=` and `Fin n` arithmetic with zero Mathlib dependencies.

</consequence>

## Datamodel text codec in Core

`Harel.Core` defines `DmCodec D` and `LawfulDmCodec D` for serializing and parsing datamodel expressions, locations and type annotations, implemented by `Null` (`Core`), `Tape` (`Tape`) and `Native` (`Native`).

- motivated_by:: [[decisions#One package with layered libraries]] {weight: primary, since: "2026-12-08"}
- amends:: [[decisions#SCXML import and export with a proven round trip]] {since: "2026-12-08", note: "Supplies expression codec laws for generic WFChart D round trip"}
- part_of:: [[capabilities#Datamodel]]
- part_of:: [[capabilities#SCXML format]]

<option id="dmcodec-in-core" outcome="chosen">

Put `DmCodec` in `Harel.Core` so `Harel.Scxml` proves `parse_print` and elaborates `scxml_file%` polymorphically over `WFChart D` without importing `Harel.Native` or `Harel.Tape`.

</option>

<option id="scxml-imports-native" outcome="rejected">

Have `Harel.Scxml` import `Harel.Native` and `Harel.Tape`: couples the format layer to every datamodel and breaks the foundation layering DAG.

</option>

## Certificate fuel decouples checking from syntactic termination

Property certificates in `Harel.Check` carry their own microstep `fuel` bound and discharge closure plus termination via `Interp.macrostep_sound` and `Spec.macrostep_deterministic`, with no import of `Harel.Termination`.

- motivated_by:: [[constraints#Macrosteps can diverge]] {weight: primary, since: "2026-12-08"}
- motivated_by:: [[decisions#One package with layered libraries]] {weight: secondary, since: "2026-12-08"}
- amends:: [[decisions#Certificate-based property checking]] {since: "2026-12-08", note: "Replaces TermCert prerequisite with certificate-carried fuel"}
- part_of:: [[capabilities#Property checking]]

<option id="cert-carried-fuel" outcome="chosen">

Carry `fuel : Nat` in `InvCert` and `WitnessCert`: when `Interp.macrostep fuel` returns `ok s'` for every `(s, e)`, soundness and determinism prove `s'` is the unique `Macrostep` successor, even on data-bounded eventless loops.

</option>

<option id="require-termcert" outcome="rejected">

Require `Harel.Termination.TermCert` in `Harel.Check`: breaks the `Check -> {Core, Native}` layering rule and rejects finite-state charts that loop on a bounded counter.

</option>

## Preorder intervals for the state tree

The `<scxml>` element is state 0 and the tree is flattened in preorder with subtree sizes, so the descendants of `i` are exactly the indices `j` with `i < j < i + size i`, and ancestry and legality reduce to arithmetic.

- motivated_by:: [[constraints#vertep-lean builds without Mathlib]] {weight: primary, since: "2026-12-08"}
- motivated_by:: [[decisions#Reference model before runtime]] {weight: secondary}
- amends:: [[decisions#WFChart subtype and three authoring surfaces]] {since: "2026-12-08", note: "How the Fin n tables are laid out"}
- part_of:: [[capabilities#Chart model]]

<option id="intervals" outcome="chosen">

Preorder numbering with subtree sizes and the interval invariant `Good` (bounds, laminar intervals, parent is the closest enclosing interval), proven once for every tree in `Harel.Core.Tree`.

</option>

<option id="parent-chain" outcome="rejected">

Parent-pointer tables with ancestry by recursion on the parent chain: every structural proof needs well-founded recursion on depth.

</option>

`WellFormed` quantifies only over finite lists, so its decider is the compositional `Decidable` instance and `wellFormed_iff` holds by construction.

## History defaults target non-history states

A history state's single default transition has no event or condition and targets non-history states: children of its parent for shallow history, descendants for deep history. History defaults are therefore acyclic without a cycle check.

- motivated_by:: [[constraints#W3C SCXML Recommendation]] {weight: primary, since: "2026-12-08", note: "SCXML 3.10 history defaults"}
- part_of:: [[capabilities#Chart model]]

<option id="non-history-targets" outcome="chosen">

Forbid history targets in history defaults: entry computation never chains through defaults, and no IRP test needs such a chain.

</option>

<option id="acyclic-check" outcome="rejected">

Allow chains and check them for cycles: entry computation would need a termination measure over default chains.

</option>

## Fuel counts stabilisation steps

`start` and `macrostep` take fuel, and each eventless microstep, internal event and extra invocation round costs one unit. `StartN` and `MacrostepN` count the same steps, so completeness says a derivation of `n` steps is computed with fuel `n`.

- motivated_by:: [[constraints#Macrosteps can diverge]] {weight: primary, since: "2026-12-08"}
- amends:: [[decisions#Relational spec, verified interpreter and termination certificate]] {since: "2026-12-08", note: "What one unit of interpreter fuel pays for"}
- part_of:: [[capabilities#Step semantics]]

<option id="microstep-fuel" outcome="rejected">

Count only microsteps: a chart that raises internal events no transition takes would loop without consuming fuel, so `settle` would not be structurally recursive.

</option>

## Transition domains computed once per microstep

A transition's exit set and entry pass use the same domain, computed from the history before the microstep records any. Appendix D recomputes the domain after recording history.

- motivated_by:: [[decisions#The specification formalises the prose]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#Step semantics]]

<option id="recompute" outcome="rejected">

Recompute the domain for entry, as Appendix D does: legality would need a proof that recording history never moves a domain.

</option>

With one domain per transition, the domains of distinct selected transitions are distinct and not nested, because their exit sets are disjoint and non-empty. Legality follows. The recomputation could only differ for a history target whose parent the microstep exits; the vertep differential (M2) checks that it never does.

## Errata checked by kernel evaluation

Each erratum's counterexample is checked by evaluating the interpreter in the kernel with `decide +kernel`, and soundness carries the result to the specification.

- motivated_by:: [[constraints#Native decide adds an axiom]] {weight: primary, since: "2026-12-08"}
- motivated_by:: [[decisions#Errata are variants and part of chart identity]] {weight: secondary}
- part_of:: [[capabilities#Step semantics]]

<option id="errata-native-decide" outcome="rejected">

Check counterexamples with `native_decide`: it adds an axiom that trusts the compiler, which the axiom check forbids.

</option>

The greedy optimal set sorts with a structural insertion sort, because the kernel does not unfold `List.mergeSort`. The errata are `nestedParallelDone` and `transitionOrder`. Under `transitionOrder`, prose 3.13 runs transition content in document order, and Appendix D runs it in the order of the atomic states that selected the transitions.

## Normal-form print binds namespaces locally

`print` declares every element's default namespace and binds its attributes' namespaces to the generated prefixes `n`, `nn`, … on the element itself, whatever its ancestors declare.

- motivated_by:: [[decisions#Proven XML subset parser]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#XML]]

<option id="minimal-declarations" outcome="rejected">

Declare a namespace only where the in-scope bindings change: shorter text, but the round-trip proof would have to carry the printer's and the parser's scopes through the tree and show they agree.

</option>

Because each element is self-contained, the round-trip proof resolves a printed start tag without knowing the enclosing scope, and the element and content lemmas hold for every scope.

## Parser loops bounded by input length

Every loop of the parser takes fuel, and each call passes the length of its input plus one, which bounds both character loops and element nesting.

- motivated_by:: [[constraints#Partial definitions are opaque to proofs]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#XML]]

<option id="wf-recursion" outcome="rejected">

Well-founded recursion on the remaining input: the kernel does not unfold it, so `decide` and kernel evaluation of the parser on concrete documents would not work.

</option>

The round-trip proof inducts on the fuel of `element` and `content` together and shows that the fuel a printed tree needs never exceeds its printed length.

## Round trip holds for exportable charts

The SCXML round trip is proven for charts satisfying `Harel.Scxml.Exportable`, not for every well-formed chart. Export cannot write every IR value in a form that import reads back the same way.

- motivated_by:: [[constraints#XML 1.0 and Namespaces]] {weight: primary, since: "2026-12-08"}
- motivated_by:: [[decisions#Proven XML subset parser]] {weight: secondary}
- part_of:: [[capabilities#SCXML format]]

<option id="normalise-on-export" outcome="rejected">

Make export escape or normalise every string, so the round trip holds for every chart. Import would then have to undo the normalisation, and the result would no longer be plain W3C SCXML.

</option>

`Exportable` asks for the following:

- strings and printed expressions are XML text;
- event and target lists are white-space-free tokens;
- extensions are in canonical order;
- every `<if>` has a clause;
- no history state has an `initial` attribute;
- the variant is `prose` or `appendixD`.

## Import fuel is the element count

`elab` recurses with fuel equal to the tree's element count plus one, and the proofs induct on that fuel, bounded by `count`.

- motivated_by:: [[constraints#Partial definitions are opaque to proofs]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#SCXML format]]

Fuel keeps import total and kernel-reducible, so `decide` can run the importer on concrete files.

## scxml_file% reflects the imported chart

`scxml_file%` evaluates the proven parser at compile time, then reflects the chart into a term through `ReflectDm`. The term's `WellFormed` proof is checked by `decide`, so the kernel never trusts the evaluator.

- motivated_by:: [[constraints#Native decide adds an axiom]] {weight: primary, since: "2026-12-08"}
- part_of:: [[capabilities#SCXML format]]

<option id="native-decide-wf" outcome="rejected">

Prove the loaded chart well-formed with `native_decide`. That would add the compiler axiom.

</option>

The evaluator (`evalLoad`) is the only `opaque` and `unsafe` code in `Harel.Scxml`. The tests scan for any other.

## Failing datamodel operations return their store

Every fallible datamodel operation returns `Except DmError α × Store`. An operation that fails still hands back the store it changed.

- motivated_by:: [[decisions#Parametric pure datamodel with errors as events]] {weight: primary, since: "2026-12-09"}
- part_of:: [[capabilities#Datamodel]]

<option id="error-drops-store" outcome="rejected">

`Except DmError (α × Store)`, as delivered in M0. A failure discards the store, so a Tape entry answered with an error is never consumed. The next request would then meet that same entry again.

</option>

The core keeps the returned store and queues `error.execution`. `ReadOnlyCond` became `(D.evalCond s ctx e).2 = s`. No theorem's statement changed.

## Tape speaks hareL4's requests and the oracle translates

The Tape datamodel records hareL4's own requests (`cond`, `expr`, `read`, `assign`, `bindLoc`, `declare`, `event`). `harel-oracle` translates vertep's requests into them.

- motivated_by:: [[decisions#Conformance by native IRP and vertep differential]] {weight: primary, since: "2026-12-09"}
- motivated_by:: [[decisions#hareL4 is the foundation of vertep-lean]] {weight: secondary}
- part_of:: [[capabilities#Datamodel]]

<option id="vertep-vocabulary" outcome="rejected">

Use vertep's `Request` type in `Harel.Tape`. That would make the general library depend on one engine's protocol, with requests such as `InitSession` and `AssignExpr` that hareL4's datamodel never makes.

</option>

The translation does three things:
- It drops session requests, and `In('id')` conditions, which the core answers.
- It splits `AssignExpr l e` into an expression read whose value is the symbol `sym e`, then an assignment of `sym e`.
- It reads `Declare` followed by `AssignExpr` as `<data id expr>`.
- It reads event data `Undefined` as no data, and the Tape requests an event whose data is `undefined` the same way (change `m6-tape-undefined-data`, found by the decide differential).

`docs/harel-oracle.md` has the full table.

## Traced interpreter beside the plain one

`startT` and `macrostepT` copy `start` and `macrostep`, recording each microstep's event and transitions. Two theorems prove that forgetting the trace gives the plain result.

- motivated_by:: [[decisions#Relational spec, verified interpreter and termination certificate]] {weight: primary, since: "2026-12-09"}
- part_of:: [[capabilities#Conformance]]

<option id="trace-in-snapshot" outcome="rejected">

Record transitions in the `Snapshot`. Every snapshot would carry a growing log, and every step theorem would have to say what happens to it.

</option>

`startT` takes the initial datamodel store, so a Tape session can start with its tape. `start` is the case `D.init`.

## Generated ids follow vertep's scheme

A `<send>` without `id` gets `<sessionid>.send.<n>` and an `<invoke>` without `id` gets `<state>.<n>`, from separate counters. The id is made before the rest of the element is evaluated.

- motivated_by:: [[decisions#Conformance by native IRP and vertep differential]] {weight: primary, since: "2026-12-09"}
- motivated_by:: [[constraints#W3C SCXML Recommendation]] {weight: secondary}
- part_of:: [[capabilities#Step semantics]]

<option id="one-counter" outcome="rejected">

One monotonic counter shared by sends and invokes, as delivered in M0. W3C leaves the form of generated ids open, but ids are visible to the chart through `idlocation` and `_event.sendid`. Traces then differ from vertep's on every chart that stores or reads one.

</option>

Because the id comes first, an `error.execution` raised later in the same `<send>` carries it as `sendid` (W3C 5.10.1). The events' `sendid` is the id only when the author gave `id` or `idlocation`. The `exposed` flag on `Effect.send` tells the system layer.

## Data declared before initial values

Every `<data>` item is declared unbound first. Initial values are then evaluated in document order: all of them under early binding, only the root's under late binding.

- motivated_by:: [[constraints#W3C SCXML Recommendation]] {weight: primary, since: "2026-12-09"}
- part_of:: [[capabilities#Datamodel]]

<option id="declare-with-value" outcome="rejected">

Declare each item with its value, one item at a time, as delivered in M0. An initial expression could not then name an item declared later in the document, and the requests no longer match vertep's, which declares every item first.

</option>

`<data>` text and `<content>` text go through the datamodel's `evalContent`, so each datamodel decides how text becomes a value.

Under late binding, entering a state for the first time sets the initial values its items give; an item with no `expr` and no content gets no second request. The vertep bridge's differential found the extra `declare` this used to issue (change `hareL4-rebase` in vertep, 2026-12-10).

## Core supports only the SCXML I/O processor

A `<send>` whose type is not the SCXML event I/O processor, or whose target is neither `#_…` nor a URI, raises `error.execution` and emits no effect.

- motivated_by:: [[constraints#W3C SCXML Recommendation]] {weight: primary, since: "2026-12-09"}
- part_of:: [[capabilities#Step semantics]]

<option id="pass-through" outcome="rejected">

Emit every send as an effect and let the system layer reject unknown types. The error would then reach the chart a macrostep late, after other events, where W3C 6.2.4 requires it immediately.

</option>

The checks run after the payload is evaluated, which is the order vertep's Rust core uses.

## Whole-suite differential with a baseline

`Tests/oracle/irp/` holds vertep's recorded IRP suite (405 documents). CI replays it, and every document that does not agree is listed in `baseline.tsv` with a category and reason.

- motivated_by:: [[decisions#Conformance by native IRP and vertep differential]] {weight: primary, since: "2026-12-09"}
- part_of:: [[capabilities#Conformance]]

<option id="erratum-each" outcome="rejected">

Record each remaining difference as an erratum. They are documents vertep rejects, or features of the native system (host-loaded `src`, `error.communication`) that M3 delivers, so they are not semantic disagreements.

</option>

The check fails when a document outside the baseline does not agree, or when a listed document's outcome changes. A fix must therefore also remove its baseline line. The differential found eleven hareL4 defects, all fixed in change `m2-irp-differential`. Change `m2-inline-markup` then added markup values ([[decisions#Markup values kept as XML fragments]]), which took agreement from 289 to 356 of 405. `docs/harel-oracle.md` lists the categories. After M3 the 17 documents first filed as M3 work still differ, because vertep's host does at the step boundary what hareL4's system layer does; they were recategorised `host-*`, and the native IRP run passes the mandatory tests among them.

## Markup values kept as XML fragments

Markup inside `<content>`, `<data>` and `<assign>` is kept in the chart IR as XML fragments (`Content.markup`). The datamodel gets it as text, and an inline child document is passed on to `<invoke>` unevaluated.

- motivated_by:: [[constraints#W3C SCXML Recommendation]] {weight: primary, since: "2026-12-09"}
- motivated_by:: [[decisions#Whole-suite differential with a baseline]] {weight: secondary}
- part_of:: [[capabilities#SCXML format]]

<option id="markup-as-text" outcome="rejected">

Store markup as an escaped string in `Content.text`. Export would then write it as escaped text, so a printed chart would no longer hold its inline child documents as XML that other tools can read.

</option>

`Harel.Core` already had `XNode` for foreign extensions, so no XML type crosses the layering. The text written for the datamodel declares a namespace only where it changes, which matches what vertep reads from the source. `parse_print` still holds: `ContentOk` asks markup to contain an element and be well-formed XML.

A lone text node is not markup, so `markupText` writes it as the text itself, unescaped. A chart read from SCXML never holds one (`ContentOk` asks for an element); the vertep bridge builds one for an inline `<invoke>` body that does not parse as markup, which vertep passes on raw, so `<` reaches the `invoke` effect as `<` and not `&lt;` (change `m6-raw-inline-text`, found by the generated differential). It keeps its surrounding whitespace too, since vertep does not trim it (change `m6-raw-inline-whitespace`, found by the decide differential).

## Native expressions keep their source

A Native expression or location is its source text together with the result of parsing it. The codec prints the source, so `LawfulDmCodec Native` holds by construction, and an expression that does not parse fails when it is evaluated.

- motivated_by:: [[decisions#Dynamic Native datamodel with optional static types]] {weight: primary, since: "2026-12-09"}
- motivated_by:: [[constraints#W3C IRP test suite]] {weight: secondary}
- part_of:: [[capabilities#Native datamodel]]

<option id="ast-codec" outcome="rejected">

Make the expression type the syntax tree, with a printer and a proof that parsing inverts it. Proving a precedence parser's round trip is large. Import would also reject an illegal expression, while the IRP tests (`conf:illegalExpr`) expect the chart to load and raise `error.execution`.

</option>

The syntax follows ECMAScript closely enough that the IRP `conf:` vocabulary translates directly. `===` and `!==` read as `==` and `!=`, `null` is the only absence, and `+` adds integers or joins strings but never mixes them.

## System changes go through guarded primitives

Every change of a system goes through a few guarded primitives. For example, one ends a session only while it is live, and one cancels a send only while it is pending. The invariants `Good` and `AllLegal` are proved one primitive at a time.

- motivated_by:: [[decisions#Effect-pure core with a separate system layer]] {weight: primary, since: "2026-12-09"}
- part_of:: [[capabilities#System layer]]

The primitives are `push`, `mapQueue`, `addTimer`, `cancelOne`, `fireOne`, `addPending`, `endOne`, `admit` and `setSession`. The effects of a step are folds of these primitives, so a new effect needs no new invariant proof unless it needs a new primitive.

- **Notes:** the trace records each delivery, cancellation and session end.
- **Numbers:** session and send numbers are never reused.
- **Theorems:** together these give the system theorems as statements about the trace. A send cancelled once is never delivered later, and a session ends (`done` or `cancelled`) at most once.

<option id="global-proof" outcome="rejected">

Prove the theorems directly over the whole step function. Each effect, the subtree cancellation and the scheduler would then be argued together, and every change to routing would reopen the proofs.

</option>

## Unreachable targets fail inside the macrostep

The core decides whether a `<send>` target is reachable, since it must raise `error.communication` during the macrostep. Before each start or macrostep the system gives the snapshot its `peers`.

Outside a system `peers` is `none`, and every target is accepted.

- motivated_by:: [[constraints#W3C IRP test suite]] {weight: primary, since: "2026-12-09"}
- part_of:: [[capabilities#System layer]]

IRP test 496 sends to `#_scxml_foo` and then raises `foo`, and expects `error.communication` first. The core already knows which invocations are active, so a target `#_<invokeid>` counts as reachable only while that invocation is active. A send to a child cancelled earlier in the same macrostep therefore fails.

<option id="system-raises" outcome="rejected">

Let the system detect unreachable targets after the macrostep and queue `error.communication` itself. The event would arrive after the session's internal events, or only after its next external event, and 496 would fail.

</option>

## IRP conf vocabulary translated in Lean

hareL4 translates the IRP's untransformed `.txml` tests itself. The translation works on the XML tree in `Harel.Conformance.Irp`, one case per `conf:` name, and follows what each name means in the W3C's `confEcma.xsl`.

- motivated_by:: [[constraints#W3C IRP test suite]] {weight: primary, since: "2026-12-09"}
- motivated_by:: [[decisions#Native expressions keep their source]] {weight: secondary}
- part_of:: [[capabilities#Conformance]]

Native has no statements, so `<conf:script/>` (`var Var1 = 1`) becomes a `<data>` item at the top level and an `<assign>` in executable content. ECMAScript's `typeof x === 'undefined'` and truthiness tests become comparisons with `null`.

- **Null datamodel:** a document written for it (test 436) runs with hareL4's Null datamodel. Its outcome is a `<log>` label, since Null has no string expressions.
- **Outcome:** a test passes when the root session logs its `pass` outcome.
- **Vocabulary:** `harel-irp --vocab` fails on any `conf:` name in a mandatory test that has no case.

<option id="vertep-transformed" outcome="rejected">

Run vertep's ECMAScript-transformed documents. Native is not ECMAScript, and the run would test a translation we do not own.

</option>

<option id="xslt" outcome="rejected">

Write a `confNative.xsl` and transform outside Lean. That would add a tool outside core and Std to the test path.

</option>

## Macrostep invariants from per-construct obligations

`Harel.Core.Invariant` turns per-construct obligations (`Preserves`) into an invariant of whole macrosteps, so a datamodel proves only what each block, condition, body, `<data>`, `done.state`, `<invoke>` and `<donedata>` does.

- motivated_by:: [[decisions#Dynamic Native datamodel with optional static types]] {weight: primary, since: "2026-12-09"}
- part_of:: [[capabilities#Step semantics]]

The invariant is indexed by the event being processed, so a transition's obligation may assume an event it matches; this is what lets `_event.data` be typed by the transition's descriptors. `historyBody` is empty for a state that is not a history state, so no transition body counts as a block that runs on any event.

<option id="generic" outcome="chosen">

One generic lifting proof in the core, reusable by any datamodel and by later invariants (M5 property checking).

</option>

<option id="direct" outcome="rejected">

A type-soundness proof by direct induction over `MacrostepN`: tied to Native and repeated for every new invariant.

</option>

## Type faults and value faults

Every Native evaluation error is a type fault (message `type error: ...`) or a value fault (division by zero, index out of range, undeclared item); type soundness promises no type fault, and value faults still raise `error.execution`.

- motivated_by:: [[decisions#Dynamic Native datamodel with optional static types]] {weight: primary, since: "2026-12-09"}
- part_of:: [[capabilities#Native datamodel]]

A data item read before its state is entered is undeclared under late binding, which no static type can rule out, so it is a value fault. A typed store therefore says only that every *declared* typed item has its type. The dynamic type `any` is the top type: a value of type `any` can be stored and passed, but no field or operator of it can be used in typed content.

<option id="undeclared-type" outcome="rejected">

Undeclared items as type faults, with every typed item required in the store: false under late binding, and the empty initial store would not be typed.

</option>

<option id="no-faults" outcome="rejected">

A type system that also rules out division by zero and out-of-range indexes: it would need refinement types.

</option>

## Termination by ranked internal events

A termination certificate ranks the internal events transition bodies queue; settling ends because queue counts per rank, from the top rank down, with a pending-invocation flag above rank 0, fall lexicographically on every step.

- amends:: [[decisions#Relational spec, verified interpreter and termination certificate]] {since: "2026-12-09", note: "Existence of termination, not a linear bound"}
- motivated_by:: [[constraints#Macrosteps can diverge]] {weight: primary, since: "2026-12-09"}
- part_of:: [[capabilities#Termination]]

A handled event of rank `r` leaves the queue and its transitions add only lower ranks; an unhandled event (rank 0) leaves and changes nothing that counts; an invocation round clears the flag and queues only unhandled errors. Eventless transitions, handled `error.*` and `done.state.*` events, and blocks outside transition bodies that queue handled events are refused, because none of them has a rank to pay with. `<foreach>` is allowed: a rank bounds what one body run queues however often its loop runs.

<option id="ranked-lex" outcome="chosen">

Ranks found by longest-path relaxation and checked by `check`; `settle_terminates` by well-founded induction on the lexicographic order of fixed-length lists, then `startTotal` and `macrostepTotal` by least-fuel search.

</option>

<option id="linear-bound" outcome="rejected">

A microstep bound linear in the queue length: false for charts whose handlers raise several events each, and it needs a count of entered states that the certificate does not see.

</option>

## Certificates rebuild the invariant in the kernel

A property certificate is the fuel and an exploration round budget; the verifier rebuilds the bucketed set of reachable snapshots by structural recursion and checks it closed, so the kernel evaluates it with `decide +kernel`.

- amends:: [[decisions#Canonical Fin n state sets and bucketed certificates]] {since: "2026-12-09", note: "Buckets are rebuilt, not carried"}
- amends:: [[decisions#Certificate fuel decouples checking from syntactic termination]] {since: "2026-12-09", note: "Fuel plus a round budget, or fuel plus an event trace"}
- part_of:: [[capabilities#Property checking]]

The elaborator's `decide` cannot unfold the interpreter's well-founded definitions, but the kernel can, so verifiers are run with `decide +kernel`, which adds no axiom. Snapshot equality is decided field by field and proven sound (`snapEq_sound`); a datamodel needs decided equality of its store and values.

<option id="rebuild" outcome="chosen">

Carry only numbers (fuel, rounds) or an event trace; the kernel explores and checks closure, at twice the macrosteps of exploring once.

</option>

<option id="carry-snapshots" outcome="rejected">

Carry the snapshot list in the certificate: it needs a term for every snapshot, written out or quoted by a meta-program, for no saving in kernel work.

</option>

<option id="native-explore" outcome="deferred">

Exploring Native charts with finite-typed data: Native values and stores have no decided equality yet, so the checker refuses them and names an unbounded item when there is one.

</option>

## Step obligations apart from macrostep obligations

`Preserves` extends `StepObligations` (what each instruction of a microstep must keep) and has `CondKeeps` (what guard evaluation must keep), so an invariant of one microstep on one event can be proven without the obligations of whole macrosteps.

- amends:: [[decisions#Macrostep invariants from per-construct obligations]] {since: "2026-12-09", note: "Microstep-level lemmas take only what they use"}
- motivated_by:: [[decisions#Termination by ranked internal events]] {weight: primary, since: "2026-12-09"}
- part_of:: [[capabilities#Step semantics]]

The termination proof keeps an invariant that holds only while one event is processed ("the queue is the old queue plus events of lower rank"), which no `pop` or `bind` obligation can keep; `microstep_holds` and `noMicrostep_holds` now ask only for `StepObligations` and `CondKeeps`.

## Dsl sits on Scxml

`Harel.Dsl` imports `Harel.Xml` and `Harel.Scxml` as well as `Harel.Core` and `Harel.Native`, so a DSL chart can carry its SCXML round trip as a theorem.

- amends:: [[decisions#One package with layered libraries]] {since: "2026-12-09", note: "Dsl may import Xml and Scxml"}
- motivated_by:: [[decisions#WFChart subtype and three authoring surfaces]] {weight: primary, since: "2026-12-09"}
- part_of:: [[capabilities#Authoring]]

The DSL also reuses `scxml_file%`'s term reflection (`Harel.Scxml.Reflect`), and its `ReflectDm Native` instance lets `scxml_file%` read Native documents.

<option id="dsl-on-scxml" outcome="chosen">

Dsl imports Scxml. *Surfaces Agree* becomes a theorem per chart, and there is one reflection of charts as terms.

</option>

<option id="dsl-below-scxml" outcome="rejected">

Keep Dsl on Core and Native only. Dsl would need its own copy of the chart reflection, and the round trip of a DSL chart could be checked only in tests.

</option>

## statechart elaborates to checked declarations

`statechart name where …` builds a `Chart Native` and a `Sig` while elaborating, reports each error at its element, then declares `name`, `name.sig`, `name.typed` and `name.roundTrip`, proven by kernel evaluation.

- motivated_by:: [[decisions#WFChart subtype and three authoring surfaces]] {weight: primary, since: "2026-12-09"}
- motivated_by:: [[decisions#Certificates rebuild the invariant in the kernel]] {weight: secondary, note: "decide +kernel, no new axiom"}
- part_of:: [[capabilities#Authoring]]

The checks run in a fixed order:

1. duplicate states and undeclared targets;
2. data types, declared or inferred from the initial value;
3. each condition, action and data item, with the innermost failing action reported;
4. `WellFormed`, at the state the first failed rule names;
5. the whole-chart type check and exportability.

Every keyword except `statechart` is non-reserved, so `state`, `final`, `on`, `data` and the rest stay ordinary identifiers in files that import `Harel.Dsl`.

<option id="meta-chart" outcome="chosen">

Build the chart as a value in the elaborator, run the compiled checkers on it for positioned errors, and reflect it as a term with `Harel.Scxml.Reflect.chart`.

</option>

<option id="macro-expansion" outcome="rejected">

Expand the syntax into a structure literal and let `decide` fail. Every error would be reported at the whole command, and a failed `decide` does not say which rule failed.

</option>

<option id="reserved-keywords" outcome="rejected">

Reserved keywords (`"state"`): they would break `.state`, `.final` and `.send` in every file that imports the DSL.

</option>

## vertep rebase staged behind a bridge

The rebase of vertep-lean onto hareL4 is staged as its own change in the vertep repository, `hareL4-rebase`:

1. the toolchain and the dependency;
2. a bridge from vertep's IR to hareL4 charts, with a well-formedness theorem and the Rust corpus replayed through hareL4;
3. the consumers above the step;
4. the RDF proofs;
5. deletion of vertep-lean's IR, WellFormed, Step and Select.

- amends:: [[decisions#hareL4 is the foundation of vertep-lean]] {since: "2026-12-09", note: "The rebase is staged; M6's DSL half is delivered first"}
- motivated_by:: [[constraints#vertep journals must replay]] {weight: primary, since: "2026-12-09"}

About 27k lines of vertep-lean depend on the four modules, 13.3k of them in the RDF projection and its round trip, which are stated over vertep's IR. The Rust differential moves to `harel-oracle`'s request translation ([[decisions#Tape speaks hareL4's requests and the oracle translates]]).

<option id="staged" outcome="chosen">

A bridge first, then consumers one at a time with the old step still running as a check, and deletion last.

</option>

<option id="big-bang" outcome="rejected">

Rewrite every consumer in one change: nothing would check the move while it happens.

</option>

## Distributed through Reservoir

hareL4 is consumed as a Lake git dependency at a version tag (`v0.1.0` first) and is listed on Reservoir, which indexes public GitHub packages with a root `lake-manifest.json`, an OSI licence GitHub detects and two stars.

- motivated_by:: [[decisions#One package with layered libraries]] {weight: primary, since: "2026-12-09"}
- motivated_by:: [[decisions#Lean core and Std only]] {weight: secondary, since: "2026-12-09", note: "No dependencies means a consumer builds hareL4 from source with nothing else to resolve"}
- part_of:: [[capabilities#Verification hygiene]]

The lakefile carries Reservoir's metadata: description, keywords, homepage and both licence files. The `license` field stays `MIT OR Apache-2.0`, although Reservoir displays only single SPDX identifiers, because the dual licence is a requirement. Inclusion goes by the licence GitHub detects, Apache-2.0.

<option id="tag-and-git" outcome="chosen">

Version tags matching Lake's default `versionTags` (`v` and a digit), so Reservoir and `require ... @ "v0.1.0"` pick the same revisions.

</option>

<option id="single-licence" outcome="rejected">

Declaring `license := "Apache-2.0"` for Reservoir's display: it would misstate the licence and break the Licence requirement.

</option>

## Invoke evaluates every attribute before failing

Starting an `<invoke>` takes its id first, stopping if storing it fails. It then evaluates `type`, `src`, the content and the payload, each even after one has failed, raises one `error.execution`, and starts nothing.

- motivated_by:: [[constraints#vertep journals must replay]] {weight: primary, since: "2026-12-10"}
- part_of:: [[capabilities#Step semantics]]

`Plan.evalInvoke` attempts each part with `EM.attempt`, delivered by change `m6-rebase-support`, so a failure becomes a value and the store changes before it stay. W3C SCXML 6.4 requires `error.execution` and no invocation, but leaves the order of evaluation open. vertep's Rust core evaluates everything, so its journals record every request; hareL4 must issue the same requests for those journals to replay. The vertep bridge's generated differential found the difference (change `hareL4-rebase`, task 2.4). The message of that event is the error of the most recent datamodel call when it failed, else the generic `execution error`: vertep's `last_error` is replaced by every call, so an error is reported only while no later call succeeded; change `m6-invoke-last-call-error` made `evalInvoke` do the same, after a chart with a failing `typeexpr` and a readable `namelist` showed the generic message in vertep.

<option id="evaluate-all" outcome="chosen">

Evaluate everything, then fail once: the requests match vertep's.

</option>

<option id="erratum" outcome="rejected">

Keep stopping at the first failure and record an erratum: vertep journals with a failing invoke would not replay.

</option>

## Budgeted traced macrostep

The traced interpreter gets a budgeted mode. It stops after a given number of microsteps and returns the microsteps taken, the snapshot reached and an exhausted flag. It is proven to agree with the fuel interpreter whenever the budget is not reached.

- motivated_by:: [[constraints#vertep journals must replay]] {weight: primary, since: "2026-12-10"}
- motivated_by:: [[constraints#Macrosteps can diverge]] {weight: secondary}
- amends:: [[decisions#Traced interpreter beside the plain one]]
- part_of:: [[capabilities#Step semantics]]

`Interp.settleB`, `startB` and `macrostepB` (change `m6-rebase-support`) copy vertep's charge points. Each microstep that takes transitions is charged, the external event's included, and so is each internal event. Entry, an external event that enables nothing, and invocation rounds are free. The charge comes after the selection's guards, and with nothing left the run stops there. `macrostepB_within` and `macrostepB_enough` tie it to `macrostepT`, and fuel still bounds the recursion.

vertep's step returns a partial macrostep when its microstep budget runs out (Rust `BudgetExceeded { partial }`), and its journals record it. Fuel, which bounds recursion and gives nothing back, cannot take the budget's place once vertep-lean steps through hareL4.

<option id="in-hareL4" outcome="chosen">

A budgeted mode in hareL4's traced interpreter, with a theorem linking it to the fuel interpreter.

</option>

<option id="in-vertep" outcome="rejected">

vertep wraps hareL4's microstep loop with its own counter: vertep would own part of the stepping loop again.

</option>

## Session cancellation in the core

The core gets a `cancel` operation. It exits the configuration in exit order, running `onexit` and cancelling active invocations, then halts the session as cancelled. It has a specification rule and proofs like `start` and `macrostep`.

- motivated_by:: [[constraints#vertep journals must replay]] {weight: primary, since: "2026-12-10"}
- part_of:: [[capabilities#Step semantics]]

`Interp.cancel` (change `m6-rebase-support`) runs the halt path (`haltInstrs`, then `finish`) and drops the internal queue. `Spec.Cancel` is its two-rule relation, with `cancel_sound`, `cancel_complete` and `cancel_deterministic`. vertep cancels a session by exiting every state, which records `SessionDone { cancelled: true }`. The system layer needs the same operation for cancelled child sessions.

<option id="core-cancel" outcome="chosen">

A core operation with a specification rule, general enough for the system layer.

</option>

<option id="vertep-cancel" outcome="rejected">

vertep builds cancellation from hareL4's exit instructions: the rule would sit outside the proven core.

</option>

<option id="status-cancelled" outcome="rejected">

A `Status.cancelled` constructor: every match on `Status` in the core, Native, Termination and System proofs would change, for a flag only the oracle reads.

</option>

## vertep adopts hareL4's well-formedness

vertep's Rust validator takes on the rules hareL4's `WellFormed` checks beyond its own, so every chart vertep accepts bridges, and the bridge theorem (task 2.2) has no side conditions.

- motivated_by:: [[decisions#hareL4 is the foundation of vertep-lean]] {weight: primary, since: "2026-12-10"}
- part_of:: [[capabilities#Chart model]]

The rules are these: state and data ids are XML `NCName`s, event names are not empty, a `<history>` has exactly one default transition, and extensions are in a foreign namespace and well formed.

Done 2026-12-11 (vertep task 2.2): the proof found two more rules, now in vertep too: a history default targets non-history states (siblings, for a shallow history) and an `<if>` has a branch. vertep proves `toHarel_wellFormed` from its `WellFormed` and these rules. One limit stays: vertep does not parse an element extension's XML, so such an extension can still be refused by the bridge.

<option id="vertep-adopts" outcome="chosen">

vertep validates with hareL4's rules; stored charts that break them get a migration note.

</option>

<option id="side-conditions" outcome="rejected">

Prove vertep `WellFormed` with extra conditions gives hareL4's `WellFormed`: charts failing the conditions could not run once vertep's own step is deleted.

</option>

<option id="repair" outcome="rejected">

The bridge repairs charts, for example by giving a history without a default its parent's initial state: the translation would change the chart and need its own preservation proof.

</option>
