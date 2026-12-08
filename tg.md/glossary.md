---
type: Concept
status: draft
---
# Glossary

Terms with one exact meaning in hareL4.

## Snapshot

The complete state of one session between macrosteps: configuration, history values, datamodel store, internal queue, running invocations and known send identifiers.

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Effect-Pure Session"}

## Legal configuration

A set of active states that contains the root, has one active child per active compound state, all children of an active parallel state, the parent of every active state, and no history state.

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Legal Configurations"}

## Microstep and macrostep

A microstep takes one optimal transition set; a macrostep runs microsteps on eventless transitions and internal events until stable, after one external event.

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Relational Specification"}

## Optimal transition set

The set of enabled transitions in which no two conflict and no omitted enabled transition preempts a member under the variant's priority order.

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Transition Selection"}

## Variant

A selection policy plus one flag per erratum, under which a chart runs; `prose` follows the W3C prose and `appendixD` follows W3C Appendix D.

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Variant"}
- defines:: [[capabilities#SCXML format]] {note: "OpenSpec scxml-format: Variant Attribute"}

## Erratum

A point where the W3C prose and Appendix D give different behaviour, recorded as a variant flag, a counterexample chart and a theorem that the variants differ on it.

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Errata Are Checked Artefacts"}

## Datamodel

The pure, total interface that evaluates a chart's conditions, expressions and assignments; Null, Tape and Native are its instances.

- defines:: [[capabilities#Datamodel]] {note: "OpenSpec datamodel: Datamodel Interface"}

## Effect

An action a step asks its environment to perform (`send`, `cancel`, `invoke`, `uninvoke`, `log`), returned as data by the core and performed by the system layer or vertep.

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Effect-Pure Session"}

## WFChart

A chart together with a proof that it is well formed, compiled to tables indexed by `Fin n`; the type every public semantic API takes.

- defines:: [[capabilities#Chart model]] {note: "OpenSpec chart-model: WFChart With Compiled Tables"}

## Enabled events

The event names that would fire at least one transition from a snapshot, for some payload satisfying a payload predicate.

- defines:: [[capabilities#Step semantics]] {note: "OpenSpec step-semantics: Enabled Events"}

## Termination certificate

Evidence that every macrostep of a chart ends within a bound, produced by a decidable check of its eventless and raise graph.

- defines:: [[capabilities#Termination]] {note: "OpenSpec termination: Termination Certificate"}

## Property certificate

An inductive invariant or a witness trace that a kernel-checked verifier turns into a theorem about a chart.

- defines:: [[capabilities#Property checking]] {note: "OpenSpec property-checking: Certificates"}

## Theorem-bound requirement

An OpenSpec requirement that says "SHALL prove" and names, on a `Theorem:` line, each Lean theorem that discharges it.

- defines:: [[capabilities#Verification hygiene]] {note: "OpenSpec verification-hygiene: Theorem-Bound Requirements"}
