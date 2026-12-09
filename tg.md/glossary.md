---
type: Concept
status: draft
---
# Glossary

Terms with one exact meaning in hareL4.

## Snapshot

The state of one session between macrosteps: canonical `Fin n` configuration and history, datamodel store, internal queue, active invocations, known send ids, monotonic id counter, and termination/`donedata` status.

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Effect-Pure Session"}

## Legal configuration

A set of active states that contains the root, has one active child per active compound state, all children of an active parallel state, the parent of every active state, and no history state.

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Legal Configurations"}

## Microstep and macrostep

A microstep takes one optimal transition set; a startup or event macrostep runs microsteps on eventless transitions and internal events until stable or top-level final.

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Relational Specification"}

## Optimal transition set

The unique DAG kernel of enabled transitions: pairwise conflict-free, with every omitted enabled transition preempted by some selected member under the variant's priority order.

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Transition Selection"}

## Variant

A selection policy plus one flag per `Erratum` constructor, under which a chart runs; `prose` follows the W3C prose and `appendixD` follows W3C Appendix D.

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Variant"}
- defines:: [[capabilities#SCXML format]] {note: "OpenSpec scxml-format: Variant Attribute"}

## Erratum

A point where W3C prose and Appendix D differ, recorded as an `Erratum` constructor, a counterexample chart, and a theorem that toggling that single flag on `prose` changes the macrostep.

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Errata Are Checked Artefacts"}

## Datamodel

The pure, total `Store`-threading interface that evaluates a chart's conditions, expressions and assignments, paired with `DmCodec` for SCXML serialization; Null, Tape and Native are its instances.

- defines:: [[capabilities#Datamodel]] {note: "OpenSpec datamodel: Datamodel Interface"}

## Effect

An action a step asks its environment to perform (`send`, `cancel`, `invoke`, `uninvoke`, `log`), returned as data by the core and performed by the system layer or vertep.

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Effect-Pure Session"}

## WFChart

A chart with a `WellFormed` proof (including `NCName` ids and foreign-only `WFXml` extensions), compiled to `Fin n` tables and canonical `Fin n` state sets; the type every public semantic API takes.

- defines:: [[capabilities#Chart model]] {note: "OpenSpec chart-model: WFChart With Compiled Tables"}

## Enabled events

Three computable queries on a snapshot: `candidateEvents` (descriptor over-approximation for any `D`), `enabledEvents` (exact over a finite payload list), and `enabledEventsExact` (for one concrete payload).

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Enabled Events"}

## Termination certificate

A rank for each internal event a transition body queues, such that a handled event's transitions queue only lower-ranked events; checked by `check`, it proves that every start and macrostep ends (`certify_sound`).

- defines:: [[capabilities#Termination]] {note: "OpenSpec termination: Termination Certificate"}

## Property certificate

A fuel-carrying bucketed inductive invariant or finite witness trace that a kernel-checked verifier turns into a theorem about a chart without depending on `Harel.Termination`.

- defines:: [[capabilities#Property checking]] {note: "OpenSpec property-checking: Certificates"}

## Theorem-bound requirement

An OpenSpec requirement carrying a formal proof obligation and naming, on `Theorem:` lines, every Lean theorem that discharges it.

- defines:: [[capabilities#Verification hygiene]] {note: "OpenSpec verification-hygiene: Theorem-Bound Requirements"}
