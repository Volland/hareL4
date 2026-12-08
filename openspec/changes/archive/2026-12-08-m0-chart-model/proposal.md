# Proposal

## Why

Milestone M0 needs the chart IR before any semantics: the datamodel-generic `Chart D`, the decidable `WellFormed` predicate, and `WFChart` with the `Fin n` tables the step semantics reads. This change delivers the `chart-model` capability (milestone `m0-core`, split per capability).

Design rules touched (from `openspec/config.yaml`): 5 (charts generic over a datamodel), 8 (public APIs take `WFChart`, `NCName` ids, foreign-only `WFXml` extensions, `Fin n` tables), 13 (reference model: simple `Std` data).

## What Changes

- `Harel.Core.Basic`: `NCName`, XML characters, the small XML tree `XNode` kept for extension elements, `Extension` with its well-formedness (foreign namespace, `NCName` local name).
- `Harel.Core.Datamodel`: the `Datamodel` structure the IR is generic over, `Event`, `Ctx` (the core answers `In()`), `ReadOnlyCond`, `DmCodec` and `LawfulDmCodec` (the rest of the `datamodel` capability follows in `m0-datamodel`).
- `Harel.Core.Variant`: `Erratum` (first entry: `nestedParallelDone`), `Policy`, `Variant`, `Variant.prose`, `Variant.appendixD`; the variant is a field of `Chart`.
- `Harel.Core.Chart`: `Chart D`, `State D` (kinds `state`, `parallel`, `final`, `history deep`), `Transition`, executable content (`Action` / `Clause`), `Send`, `Invoke` with `finalize`, `DataDecl`, `DoneData`, `Initial`; the `<scxml>` element is the root state.
- `Harel.Core.Tree`: preorder flattening with subtree sizes and the interval invariant `Good` (descendants of `i` are `i < j < i + size i`), proven for every tree.
- `Harel.Core.WellFormed`: `WellFormed` with its decider and `wellFormed_iff`.
- `Harel.Core.Compiled`: `WFChart D`, its tables (parent, children, depth, kind, document-order rank, size, `lcca`) and `Compiled.parent_spec`, `Compiled.docOrder_spec`, `Compiled.lcca_spec`.
- `Harel.Core.Null`: the Null datamodel (needed by the tests; its requirement is closed in `m0-datamodel`).
- History default transitions must target non-history states, which makes them acyclic by construction (spec delta).

## Capabilities

### New Capabilities

### Modified Capabilities
- `chart-model`: the history-default rule of `WellFormed` is made precise (non-history targets: children of the parent for shallow history, descendants for deep).

## Impact

- tg.md sections: [[capabilities#Chart model]], [[decisions#WFChart subtype and three authoring surfaces]], [[decisions#Canonical Fin n state sets and bucketed certificates]], [[decisions#Errata are variants and part of chart identity]].
- Binding constraints: [[constraints#W3C SCXML Recommendation]], [[constraints#XML 1.0 and Namespaces]], [[constraints#vertep-lean builds without Mathlib]].
- Requirements implemented: `[[openspec:chart-model#Chart IR]]`, `#Extensions Preserved`, `#WellFormed Decision Procedure`, `#WFChart With Compiled Tables`, `#Chart Identity Includes Variant`. The scenarios *Semantics ignores extensions* and *Public API takes WFChart* need the step semantics and are verified by `m0-step-semantics`.
