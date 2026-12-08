# Design

## Context

`hareL4` is at its pre-M0 design baseline: 12 OpenSpec capabilities and 19 `Decision` sections in `tg.md/decisions.md` define the architecture, theorem names, and library layering before Lean 4 implementation starts. Because CI will enforce theorem existence and axiom hygiene (`propext`, `Quot.sound`, `Classical.choice` only, with no Mathlib or Batteries), every theorem signature and semantic boundary in `openspec/specs/` must be mathematically true, computable under Lean 4's totality checker, and free of cross-layer type gaps.

## Goals / Non-Goals

**Goals:**
- Eliminate every false or uncomputable theorem obligation before M0 coding begins.
- Maximize proof feasibility ("provability") in pure Lean 4 + `Std` (without Mathlib `Finset` or `native_decide`) by choosing canonical data representations and sublinear kernel-reduction certificates.
- Preserve every existing capability, library boundary, requirement name, scenario name, and `vertep` compatibility contract.

**Non-Goals:**
- Writing Lean 4 implementation code (belongs to `m0-core` through `m6-dsl-vertep-rebase`).
- Extending SCXML beyond 1.0 or adding full LTL/CTL model checking.

## Decisions

### 1. Declarative `OptimalSet` as DAG Kernel Over Evaluated Guards
- **Choice**: Factor transition selection in `Harel.Core.Spec` (for every lawful `Variant`) into (a) ordered candidate guard evaluation (`EvalGuards`, threading `D.Store` and queueing `error.execution` on guard errors) and (b) the declarative **DAG kernel** predicate `IsOptimalSet` over the resulting enabled transitions: every member is enabled, members are pairwise conflict-free, and **every omitted enabled transition is preempted by some member** under `Variant`'s priority order. `Interp.start` also takes `fuel : Nat` so initial stabilization is total.
- **Semantic scope**: Holds for every lawful `Variant`; if prose and Appendix D differ on whether preempted guards are evaluated, that difference is captured cleanly as an `Erratum` flag in `EvalGuards`.
- **Purity & Hygiene**: Purely inductive/total in `Harel.Core`, no `partial`, no Mathlib.
- `<option id="naive-no-preemptor" outcome="rejected">` Forbidding any omitted enabled transition from beating a selected member: fails to exist on 3-transition chains `t_a ≻ t_c ≻ t_b` where `t_a` conflicts with `t_c` and `t_c` conflicts with `t_b`. `</option>`
- `motivated_by`: `[[constraints#W3C SCXML Recommendation]]`, `[[constraints#Macrosteps can diverge]]`.
- `amends`: `[[decisions#Relational spec, verified interpreter and termination certificate]]`, `[[decisions#The specification formalises the prose]]`.

### 2. Computable Three-Tier `Enabled Events`
- **Choice**: Replace arbitrary existential `PayloadPred := D.Val → Prop` computation with (a) `candidateEvents` (descriptor-matched active transitions, computable for every `Datamodel D` and proven a complete over-approximation via `candidateEvents_complete`), (b) `enabledEvents (payloads : List D.Val)` over an explicit finite payload list for read-only-guard datamodels (`enabledEvents_iff`), and (c) `enabledEventsExact (payload : D.Val)` for a concrete payload (`enabledEventsExact_iff`).
- **Semantic scope**: Holds for every lawful `Variant`.
- **Purity & Hygiene**: Total and computable in `Harel.Core` without SMT or `Classical.choice`.
- `<option id="arbitrary-pred-list" outcome="rejected">` Computing `List EventName` for `∃ payload : D.Val, p payload`: undecidable over unbounded `Native` expressions and ill-typed over `Tape`. `</option>`
- `motivated_by`: `[[constraints#Existential guard satisfiability is undecidable]]`, `[[decisions#hareL4 is the foundation of vertep-lean]]`.
- `amends`: `[[decisions#Extensions preserved and enabled events specified]]`.

### 3. Canonical `Fin n` State Sets and Bucketed Fuel-Carrying Certificates
- **Choice**: Compile active state sets and history configurations in `Snapshot` to canonical document-order `Fin n` lists/bitsets (so configuration equality is Lean propositional `=` with no Mathlib `Finset` or `Quot`), embed `fuel : Nat` inside `Harel.Check` certificates (discharging closure and termination together via `Interp.macrostep_sound` + `Spec.macrostep_deterministic` without importing `Harel.Termination`), and partition invariant snapshot sets into buckets with a sound lookup function (`lookup s = true → s ∈ allSnapshots`) so Lean kernel `decide` runs in near-linear rather than quadratic `O(|I|^2)` steps.
- **Semantic scope**: Holds for every lawful `Variant`.
- **Purity & Hygiene**: Keeps `Harel.Check` importing only `Harel.Core` and `Harel.Native`, free of `native_decide` and Mathlib.
- `<option id="check-imports-termination" outcome="rejected">` Requiring `Harel.Termination.TermCert` in `Harel.Check`: breaks library layering and rejects finite-state charts with data-bounded eventless loops. `</option>`
- `<option id="flat-list-cert" outcome="rejected">` Flat `List Snapshot` membership in `decide`: `O(|I|^2 · |env|)` WHNF comparisons time out the Lean kernel on medium charts. `</option>`
- `motivated_by`: `[[constraints#Native decide adds an axiom]]`, `[[constraints#vertep-lean builds without Mathlib]]`.
- `amends`: `[[decisions#Certificate-based property checking]]`, `[[decisions#WFChart subtype and three authoring surfaces]]`.

### 4. `WFXml` Precondition and `DmCodec D` in `Harel.Core`
- **Choice**: Define decidable `WFXml : XmlTree → Prop` in `Harel.Xml` as the domain of `Harel.Xml.parse_print` (and codomain of `parse`), enforce XML `NCName` identifiers and foreign-only `WFXml` extensions in `Harel.Core.WellFormed`, and define a small `DmCodec D` + `LawfulDmCodec D` typeclass in `Harel.Core` (implemented by `Null`, `Tape`, and `Native`) so `Harel.Scxml` proves `elab_print` and `parse_print` and elaborates `scxml_file%` polymorphically without importing `Harel.Native` or `Harel.Tape`.
- **Semantic scope**: Format layer; variant-preserving (`harel:variant`).
- **Purity & Hygiene**: Total, `partial`-free, preserves the 10-library DAG.
- `<option id="unrestricted-xmltree" outcome="rejected">` Stating `parse_print` for arbitrary `XmlTree`: false on empty/adjacent text nodes, non-`NCName` names, and forbidden XML 1.0 characters. `</option>`
- `motivated_by`: `[[constraints#XML 1.0 and Namespaces]]`, `[[constraints#Partial definitions are opaque to proofs]]`.
- `amends`: `[[decisions#Proven XML subset parser]]`, `[[decisions#SCXML import and export with a proven round trip]]`.

### 5. `Tape` Fault Latching, Unified `Native` Nullability, Scoped Invoke & Full Causal Termination
- **Choice**:
  - Thread `D.Store` explicitly in `Datamodel` operations and latch `TapeMismatch` inside `Tape.Store` (surfaced by `Harel.Tape` replay) rather than throwing `DmError` (which `Harel.Core` turns into `error.execution`).
  - Unify runtime absence in `Harel.Native.Value` as `null` (6 value constructors instead of 7) while keeping `nullable τ` in `Harel.Native.Typing`.
  - Scope `Harel.System.doneInvoke_at_most_once` and `no_done_after_cancel` per child `SessionId` instance rather than static `invokeid` string across state re-entries.
  - Require `Harel.Termination.certify` to check the full internal causal graph (eventless, `<raise>`, undelayed `#_internal` `<send>`, `done.state.*`, `error.*`) with no internal-event producers inside `<foreach>`, giving a bound linear in `s.internalQueue.length` for both `startTotal` and `macrostepTotal` on arbitrary `Snapshot D`.
- **Semantic scope**: Holds for every lawful `Variant`.
- **Purity & Hygiene**: Keeps `Harel.Core` free of oracle-specific error monads and `Reachable` subtype ergonomics traps.
- `<option id="fatal-error-in-core" outcome="rejected">` Adding a second fatal error channel to `Harel.Core.Datamodel`: pollutes every core soundness, completeness, and legality theorem solely for `Tape`. `</option>`
- `motivated_by`: `[[constraints#W3C SCXML Recommendation]]`, `[[constraints#Macrosteps can diverge]]`.
- `amends`: `[[decisions#Parametric pure datamodel with errors as events]]`, `[[decisions#Dynamic Native datamodel with optional static types]]`, `[[decisions#Effect-pure core with a separate system layer]]`.

## Constraints Recognized

- **Existential guard satisfiability is undecidable**: Over a datamodel with integer arithmetic or opaque expressions, deciding `∃ payload, cond(store, payload) = true` is undecidable; binds `[[openspec:step-semantics#Enabled Events]]`.
- **XML 1.0 character and NCName domain**: Only valid `NCName`s and legal XML 1.0 characters produce valid XML text; binds `[[openspec:xml#XML Round Trip]]` and `[[openspec:chart-model#WellFormed Decision Procedure]]`.

## Risks / Trade-offs

- **[Trade-off] `certify` rejects `<raise>` inside `<foreach>` in v1** → Acceptable because bounded-data `<foreach>` charts can still be verified directly by `Harel.Check`'s fuel-carrying certificates without `TermCert`.
- **[Trade-off] `enabledEvents` requires a finite candidate payload list (or falls back to `candidateEvents`)** → Matches how `Harel.Check` (declared finite environment) and `vertep` deciders (finite action schemas or syntactic event menus) actually operate.
