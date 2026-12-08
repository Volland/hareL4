# Proposal

## Why

Milestone M0 needs the SCXML semantics of one session, stated twice and proven equal: a relational specification of the W3C prose and an executable interpreter following Appendix D. Every later capability (SCXML import, Tape, the system layer, termination, property checking) steps charts through these definitions. This change delivers the `step-semantics` capability (milestone `m0-core`, split per capability).

Design rules touched (from `openspec/config.yaml`): 1 (effect-pure core), 2 (relational spec plus verified interpreter), 3 (variants and errata), 13 (reference model: simple `Std` data).

## What Changes

- `Harel.Core.StateSet`: canonical `SSet n := Vector Bool n`.
- `Harel.Core.Snapshot`: `Snapshot`, `Status` with `donedata`, `Invocation`, `Effect`, `ExState`, `ctxOf` (the core answers `In()`), `parseDelay`.
- `Harel.Core.Exec`: executable content once, as a function and as a relation (`Spec.execL_iff`).
- `Harel.Core.Select`: descriptor matching, transition domains and exit sets, the `sourcePostorder` priority with its laws (`Variant.prose_lawful`, `Variant.appendixD_lawful`), guard evaluation (function and relation) and the declarative `Spec.Optimal`.
- `Harel.Core.Optimal`: the greedy optimal set (insertion sort, which the kernel evaluates), `greedy_optimal` and `Spec.optimal_unique`.
- `Harel.Core.Plan` and `Harel.Core.Step`: the entry pass, the instruction plan of a microstep, `Settle`, `StartN`, `MacrostepN`, `Start`, `Macrostep`, and `Interp.start`, `Interp.microstep`, `Interp.macrostep` with fuel.
- `Harel.Core.Sound`: soundness, completeness and determinism.
- `Harel.Core.Enabled`: selection theorems, `candidateEvents`, `enabledEvents`, `enabledEventsExact` and their theorems.
- `Harel.Core.Declared`: `Spec.requests_declared`.
- `Harel.Core.Errata`: counterexample charts for `nestedParallelDone` and the new erratum `transitionOrder`, and `Errata.variants_differ`, checked by kernel evaluation.
- `Harel.Core.Legal`: `Legal`, `Spec.start_legal`, `Spec.microstep_legal`.
- `Compiled.lcca` now requires a proper ancestor of every target, as W3C `findLCCA` does.

## Capabilities

### New Capabilities

### Modified Capabilities
- `step-semantics`: fuel counts every stabilisation step (eventless microsteps, internal events, extra invocation rounds), not only microsteps; legality names non-history children of parallel states; the `Erratum` list is fixed at two entries; enabled events are candidate descriptors used as event names.

## Impact

- tg.md sections: [[capabilities#Step semantics]], [[decisions#The specification formalises the prose]], [[decisions#Errata are variants and part of chart identity]], [[decisions#Relational spec, verified interpreter and termination certificate]], [[decisions#SCXML semantics with a factored selection policy]].
- Requirements implemented: every requirement of `step-semantics`. The chart-model scenarios *Semantics ignores extensions* and *Public API takes WFChart* are verified here.
