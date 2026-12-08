# Tasks

## 1. Session and content

- [x] 1.1 `Harel.Core.StateSet`, `Harel.Core.Snapshot` (`@tg: implements:: [[openspec:step-semantics#Effect-Pure Session]]`)
- [x] 1.2 `Harel.Core.Exec`: executable content as a function and a relation, `Spec.execL_iff`

## 2. Selection

- [x] 2.1 `Harel.Core.Select`: matching, domains, exit sets, priority, `Variant.prose_lawful`, `Variant.appendixD_lawful`, guard evaluation, `Spec.Optimal`
- [x] 2.2 `Harel.Core.Optimal`: `greedy`, `greedy_optimal`, `Spec.optimal_unique`

## 3. Steps

- [x] 3.1 `Harel.Core.Plan`, `Harel.Core.Step`: entry pass, plans, the `Spec` relations, the interpreter with fuel
- [x] 3.2 `Harel.Core.Sound`: `Interp.{start,microstep,macrostep}_{sound,complete}`, `Spec.{macrostep,start}_deterministic`
- [x] 3.3 `Harel.Core.Enabled`: `Interp.select_{enabled,conflictFree,optimal}`, `Spec.candidateEvents_complete`, `Spec.enabledEvents_iff`, `Spec.enabledEventsExact_iff`
- [x] 3.4 `Harel.Core.Declared`: `Spec.requests_declared`
- [x] 3.5 `Harel.Core.Errata`: counterexamples and `Errata.variants_differ`
- [x] 3.6 `Harel.Core.Legal`: `Spec.start_legal`, `Spec.microstep_legal`

## 4. Tests

- [x] 4.1 `Tests/StepSemantics.lean` with `@tg: verifies::` for every step-semantics scenario, and for chart-model's *Semantics ignores extensions* and *Public API takes WFChart*

## 5. Docs and validation

- [x] 5.1 Record the design's decisions in `tg.md/decisions.md`; update `tg.md/capabilities.md` and `tg.md/roadmap.md`
- [x] 5.2 Add `step-semantics` to `scripts/delivered-capabilities.txt`
- [x] 5.3 Run `lake build`, the checks, `openspec validate --all --strict`, `tg check`, `tg ontology check`, `tg trace step-semantics --gaps`
