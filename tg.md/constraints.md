---
type: Constraint
source: "External specifications, computability, the Lean toolchain and vertep; each section names its origin"
---
# Constraints

Rules hareL4 did not choose: what W3C SCXML, XML, computability, the Lean kernel and vertep impose on the design.

## W3C SCXML Recommendation

W3C SCXML 1.0 (Recommendation, 1 September 2015) defines the elements, the normative semantics in its prose, and the error events a processor must raise.

- constrains:: [[decisions#SCXML semantics with a factored selection policy]] {strength: must, source: "W3C SCXML 1.0"}
- constrains:: [[decisions#Parametric pure datamodel with errors as events]] {strength: must, source: "W3C SCXML 1.0, 4.9 and 5.10"}
- constrains:: [[decisions#Invoke evaluates every attribute before failing]] {strength: must, source: "W3C SCXML 1.0, 6.4"}
- constrains:: [[decisions#Session cancellation in the core]] {strength: must, source: "W3C SCXML 1.0, Appendix D exitInterpreter"}

It binds the OpenSpec requirements `step-semantics` *Relational Specification* and *No Undeclared Locations*, and `datamodel` *Errors Become Events*.

## Appendix D is informative

The interpretation algorithm in Appendix D of W3C SCXML is informative, not normative, and differs from the prose on some edge cases.

- constrains:: [[decisions#The specification formalises the prose]] {strength: must, source: "W3C SCXML 1.0, Appendix D"}

It binds the OpenSpec requirements `step-semantics` *Errata Are Checked Artefacts*.

## W3C IRP test suite

The W3C Implementation Report Plan tests are `.txml` templates using an abstract `conf:` vocabulary, translated per datamodel; some are mandatory, some optional.

- constrains:: [[decisions#Conformance by native IRP and vertep differential]] {strength: must, source: "W3C SCXML IRP"}

It binds the OpenSpec requirements `conformance` *Native IRP Run* and `native-datamodel` *IRP Vocabulary Covered*.

## XML 1.0 and Namespaces

SCXML documents are XML 1.0 with Namespaces in XML; DOCTYPE and external entities are unsafe and unneeded, and only legal XML 1.0 characters and `NCName`s serialize validly.

- constrains:: [[decisions#Proven XML subset parser]] {strength: must, source: "W3C XML 1.0 and Namespaces in XML 1.0"}
- constrains:: [[decisions#SCXML import and export with a proven round trip]] {strength: must, source: "W3C XML Namespaces NCName"}

It binds the OpenSpec requirements `xml` *XML Subset*, *Hostile Input Rejected* and *XML Round Trip*, and `chart-model` *WellFormed Decision Procedure*.

## No XML parser in Lean core

The pinned Lean toolchain ships no XML parser; the former `Lean.Data.Xml` is gone and was `partial`.

- constrains:: [[decisions#Proven XML subset parser]] {strength: must, source: "Lean toolchain contents"}

## Partial definitions are opaque to proofs

A `partial def` in Lean has no usable equations in the logic, so nothing can be proven about what it computes.

- constrains:: [[decisions#Proven XML subset parser]] {strength: must}

It binds the OpenSpec requirements `xml` *Total Parser*.

## Native decide adds an axiom

`native_decide` trusts the compiler through the axiom `Lean.ofReduceBool`, which `#print axioms` reports.

- constrains:: [[decisions#Certificate-based property checking]] {strength: must, source: "Lean 4 reference, native_decide"}
- constrains:: [[decisions#Canonical Fin n state sets and bucketed certificates]] {strength: must, source: "Lean 4 kernel reduction budget"}

It binds the OpenSpec requirements `verification-hygiene` *Axiom Hygiene*.

## Macrosteps can diverge

An SCXML startup or event macrostep can run forever through eventless transitions, internal events or unbounded `<foreach>` raises, so total Lean execution needs fuel or a causal bound.

- constrains:: [[decisions#Relational spec, verified interpreter and termination certificate]] {strength: must, source: "W3C SCXML 1.0, 3.13"}
- constrains:: [[decisions#Certificate fuel decouples checking from syntactic termination]] {strength: must, source: "W3C SCXML 1.0, 3.13"}
- constrains:: [[decisions#Budgeted traced macrostep]] {strength: must, source: "W3C SCXML 1.0, 3.13"}

It binds the OpenSpec requirements `step-semantics` *Executable Interpreter* and `termination` *Termination Certificate*.

## Existential guard satisfiability is undecidable

Deciding whether some payload in an infinite or opaque datamodel domain satisfies an arbitrary transition condition is undecidable, so total `Core` queries cannot solve unconstrained existential guards.

- constrains:: [[decisions#Extensions preserved and enabled events specified]] {strength: must, source: "Rice and Matiyasevich"}

It binds the OpenSpec requirements `step-semantics` *Enabled Events*.

## vertep journals must replay

vertep promises that a journal replays to the same states; changing the semantics its charts run under would break existing journals.

- constrains:: [[decisions#Errata are variants and part of chart identity]] {strength: must, source: "vertep README and decisions"}
- constrains:: [[decisions#Invoke evaluates every attribute before failing]] {strength: must, source: "vertep-lean startInvoke"}
- constrains:: [[decisions#Budgeted traced macrostep]] {strength: must, source: "vertep-lean charge"}
- constrains:: [[decisions#Session cancellation in the core]] {strength: must, source: "vertep-lean exitInterpreter"}

It binds the OpenSpec requirements `conformance` *vertep Migration Gate* and *Oracle Budget And Cancel*.

## vertep-lean builds without Mathlib

vertep-lean depends only on Lean core, `Std` and LeanRDF, so anything it depends on must not bring Mathlib or Batteries.

- constrains:: [[decisions#Lean core and Std only]] {strength: must, source: "vertep/lean/vertep-lean/lake-manifest.json"}
- constrains:: [[decisions#Canonical Fin n state sets and bucketed certificates]] {strength: must, source: "No Mathlib Finset"}

It binds the OpenSpec requirements `verification-hygiene` *Dependency Policy*.
