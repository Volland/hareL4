# Tasks

## 1. IR

- [x] 1.1 `Harel.Core.Basic`: `NCName`, `XNode`, `Extension` (`@tg: implements:: [[openspec:chart-model#Extensions Preserved]]`)
- [x] 1.2 `Harel.Core.Datamodel`: `Datamodel`, `Event`, `Ctx`, `ReadOnlyCond`, `DmCodec`, `LawfulDmCodec`
- [x] 1.3 `Harel.Core.Variant`: `Erratum`, `Policy`, `Variant`, `prose`, `appendixD`
- [x] 1.4 `Harel.Core.Chart`: `Chart D` and its parts (`@tg: implements::` Chart IR, Chart Identity Includes Variant)

## 2. Well-formedness

- [x] 2.1 `Harel.Core.Tree`: preorder flattening, `Good`, occurrence lemmas
- [x] 2.2 `Harel.Core.WellFormed`: `WellFormed`, `wellFormed`, theorem `Harel.Core.wellFormed_iff` (axiom check)

## 3. WFChart

- [x] 3.1 `WFChart D` and its tables (`@tg: implements:: [[openspec:chart-model#WFChart With Compiled Tables]]`)
- [x] 3.2 Theorems `Harel.Core.Compiled.parent_spec`, `Harel.Core.Compiled.docOrder_spec`, `Harel.Core.Compiled.lcca_spec` (axiom check)
- [x] 3.3 `Harel.Core.Null` for the tests

## 4. Tests

- [x] 4.1 `Tests/ChartModel.lean` with `@tg: verifies::` for Datamodel-generic chart, vertep attribute kept, Decider agrees, Duplicate identifier rejected, Parent table, Variant distinguishes charts
- [x] 4.2 Leave *Semantics ignores extensions* and *Public API takes WFChart* to `m0-step-semantics`, which owns the step

## 5. Docs and validation

- [x] 5.1 Record the design's decisions in `tg.md/decisions.md`; update `tg.md/capabilities.md` and `tg.md/roadmap.md`
- [x] 5.2 Add `chart-model` to `scripts/delivered-capabilities.txt`
- [x] 5.3 Run `lake build`, the checks, `openspec validate --all --strict`, `tg check`, `tg ontology check`, `tg trace chart-model --gaps`
