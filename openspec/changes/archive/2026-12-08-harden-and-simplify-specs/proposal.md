# Proposal

## Why

An architectural and formal-methods audit of the pre-M0 design specifications (`openspec/specs/`) and decision graph (`tg.md/decisions.md`) uncovered ten proof-blocking defects, mathematical falsehoods, and avoidable proof-complexity traps that would stall implementation across M0–M5:

1. **Undecidable `enabledEvents` signature (`step-semantics`)**: Computing `List EventName` for an existential predicate `"for some payload"` over an arbitrary `Datamodel D` (such as unbounded `Native` arithmetic/strings or opaque `Tape`) is undecidable.
2. **Non-existent declarative `OptimalSet` (`step-semantics`)**: Requiring *"no omitted enabled transition preempting a member"* has **no solution** on valid three-transition parallel conflict chains `t_a ≻ t_c ≻ t_b` where `t_a` conflicts with `t_c` and `t_c` conflicts with `t_b` (the true condition is the unique DAG kernel: every omitted enabled transition is preempted by some selected member). Guard evaluation side effects (`error.execution` and `Tape` cursor movement) also need factoring from declarative selection, and `Interp.start` needs `fuel` because initial startup can diverge.
3. **Unprovable XML and SCXML round-trip theorems (`xml`, `scxml-format`, `chart-model`)**: `Harel.Xml.parse_print` is false on arbitrary `XmlTree` values (invalid `NCName`s, forbidden XML 1.0 control characters, empty/adjacent text nodes, duplicate attributes). `Harel.Scxml.parse_print` cannot be stated for `WFChart D` without a `DmCodec D` interface in `Harel.Core`, `NCName` state/data IDs, and foreign-only `WFXml` extensions.
4. **`Tape` mismatches swallowed as SCXML `error.execution` (`datamodel`)**: Returning `DmError` on a tape mismatch causes `Harel.Core` to catch it and enqueue `error.execution` instead of failing the differential replay.
5. **False constant-bound `Termination` theorem (`termination`)**: An acyclic eventless-and-`<raise>` chart with `<foreach array="_event.data"><raise event="tick"/></foreach>` takes arbitrarily many microsteps, falsifying a constant chart-only bound; `<send target="#_internal">`, `done.state.*`, and `error.*` also enqueue internal events, and `startTotal` was missing.
6. **False per-`invokeid` theorems on state re-entry (`system-layer`)**: Re-entering a state with a static `<invoke id="sub">` legitimately delivers `done.invoke.sub` more than once across distinct child session instances.
7. **Layering contradiction and quadratic kernel blowup (`property-checking`)**: `Harel.Check` required a `TermCert` from `Harel.Termination` while forbidden to import it, rejecting finite data-bounded loops, and linear `List Snapshot` scans in `decide` hit an `O(|I|^2)` Lean kernel reduction cliff.
8. **Runtime `null` vs `optional` duplication (`native-datamodel`)**: Having both `null` and `optional` runtime `Value` constructors creates three absence representations (`null`, `none`, `some null`), inflating M3/M4 proofs by ~25%.
9. **Vacuous / anti-IRP `No Undeclared Locations` and self-referential CI check (`step-semantics`, `verification-hygiene`)**: W3C IRP requires charts with `<assign location="undeclared"/>` to load and raise `error.execution` at runtime; `verification-hygiene#Theorem-Bound Requirements` matched its own `"SHALL prove"` substring without a `Theorem:` line.
10. **Typed graph gaps (`tg.md/`)**: Constraints named bound OpenSpec requirements only in prose rather than typed `constrains::` edges, and `decisions.md` lacked `supersedes:: [[adr:0001]]` and amendments for the hardened representations.

## What Changes

- Harden and simplify 10 capability specifications (preserving all existing requirement and scenario identifiers while tightening preconditions, fixing theorem scopes, and adding missing theorems `Harel.Core.Spec.candidateEvents_complete`, `Harel.Xml.wfXml_iff`, `Harel.Xml.parse_wf`, and `Harel.Termination.startTotal_eq`).
- Simplify `Snapshot` and `WFChart` around canonical `Fin n` state sets (eliminating setoid quotients without Mathlib `Finset`), unify runtime `null` with static `nullable τ` in `Harel.Native`, decouple `Harel.Check` from `Harel.Termination` via certificate-carried `fuel` and bucketed snapshot lookup, and place a tiny `DmCodec D` interface in `Harel.Core`.
- Amend `tg.md/decisions.md`, `tg.md/constraints.md`, `tg.md/glossary.md`, `tg.md/overview.md`, `openspec/config.yaml`, `README.md`, and `site/index.html` with full typed edges so all specs, decisions, and validators agree.

## Capabilities

### New Capabilities

### Modified Capabilities
- `chart-model`: Require XML `NCName` state/data IDs, foreign-only `WFXml` extensions, I/O-free external `src` metadata, and canonical `Fin n` state-set representation.
- `step-semantics`: Fix declarative `OptimalSet` DAG-kernel quantifier, factor guard evaluation from selection, add `fuel` to `Interp.start`, add ID counter and termination/`donedata` to `Snapshot`, toggle individual `Erratum` flags, make `enabledEvents` computable via `candidateEvents` and finite payload lists, and make `requests_declared` IRP-sound.
- `datamodel`: Make `Store`-threading and `ReadOnlyCond` explicit, add `DmCodec D` / `LawfulDmCodec D` in `Harel.Core`, and latch `TapeMismatch` in `Tape.Store` outside `DmError`.
- `native-datamodel`: Unify runtime absence as `null` (keeping static `nullable τ`) and provide `LawfulDmCodec Native`.
- `xml`: Define decidable `WFXml` (`wfXml_iff`, `parse_wf`) as the precondition of `Harel.Xml.parse_print`.
- `scxml-format`: Require collision-free generated `NCName` IDs and `[DmCodec D] [LawfulDmCodec D]` on round-trip theorems and `scxml_file%`.
- `termination`: Cover the full internal causal graph (`<raise>`, undelayed `#_internal` sends, `done.state.*`, `error.*`), forbid `<foreach>` internal-event producers, make bounds linear in `s.internalQueue.length`, and add `startTotal` (`startTotal_eq`).
- `system-layer`: Distinguish relational `SystemStep` from fuel-bounded `runSystemStep` and scope `doneInvoke_at_most_once` and `no_done_after_cancel` per child session instance.
- `property-checking`: Remove `Harel.Termination` dependency by carrying `fuel` in certificates and use bucketed `Fin n` snapshot lookup for kernel `decide`.
- `verification-hygiene`: Disambiguate `Theorem-Bound Requirements` matching rule so meta-requirements citing the rule phrase do not self-trigger failure.

## Impact

- **Milestones**: Affects design baseline across `m0-core`, `m1-scxml`, `m2-tape-differential`, `m3-native-system-irp`, `m4-native-types`, and `m5-termination-check`, touching Design Rules 1, 2, 4, 5, 6, 7, 8, 9, 11, and 14 in `openspec/config.yaml`.
- **Intent Graph (`tg.md/`)**: Updates `tg.md/decisions.md` (amending existing decisions and recording `Canonical Fin n state sets and bucketed certificates`, `Datamodel text codec in Core`, and `Certificate fuel decouples checking from syntactic termination`), `tg.md/constraints.md` (adding typed `constrains::` edges to OpenSpec requirements plus new constraints), `tg.md/glossary.md`, and `tg.md/overview.md`.
- **OpenSpec Requirements Modified**:
  - `[[openspec:chart-model#Chart IR]]`, `[[openspec:chart-model#Extensions Preserved]]`, `[[openspec:chart-model#WellFormed Decision Procedure]]`, `[[openspec:chart-model#WFChart With Compiled Tables]]`
  - `[[openspec:step-semantics#Effect-Pure Session]]`, `[[openspec:step-semantics#Relational Specification]]`, `[[openspec:step-semantics#Errata Are Checked Artefacts]]`, `[[openspec:step-semantics#Executable Interpreter]]`, `[[openspec:step-semantics#Interpreter Completeness]]`, `[[openspec:step-semantics#Determinism]]`, `[[openspec:step-semantics#Enabled Events]]`, `[[openspec:step-semantics#No Undeclared Locations]]`
  - `[[openspec:datamodel#Datamodel Interface]]`, `[[openspec:datamodel#Tape Datamodel]]`
  - `[[openspec:native-datamodel#Native Values And Expressions]]`, `[[openspec:native-datamodel#Static Type System]]`
  - `[[openspec:xml#XML Round Trip]]`
  - `[[openspec:scxml-format#SCXML Import]]`, `[[openspec:scxml-format#SCXML Round Trip]]`, `[[openspec:scxml-format#SCXML Files As Lean Definitions]]`
  - `[[openspec:termination#Termination Certificate]]`, `[[openspec:termination#Total Macrostep For Certified Charts]]`
  - `[[openspec:system-layer#System State]]`, `[[openspec:system-layer#SCXML Invoke]]`
  - `[[openspec:property-checking#Finite Charts]]`, `[[openspec:property-checking#Certificates]]`
  - `[[openspec:verification-hygiene#Theorem-Bound Requirements]]`
