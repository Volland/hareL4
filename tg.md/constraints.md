---
type: Constraint
source: "External specifications, the Lean toolchain and vertep; each section names its origin"
---
# Constraints

Rules hareL4 did not choose: what W3C SCXML, XML, the Lean kernel and vertep impose on the design.

## W3C SCXML Recommendation

W3C SCXML 1.0 (Recommendation, 1 September 2015) defines the elements, the normative semantics in its prose, and the error events a processor must raise.

- constrains:: [[decisions#SCXML semantics with a factored selection policy]] {strength: must, source: "W3C SCXML 1.0"}

It binds the OpenSpec requirements `step-semantics` *Relational Specification*, `datamodel` *Errors Become Events*.

## Appendix D is informative

The interpretation algorithm in Appendix D of W3C SCXML is informative, not normative, and differs from the prose on some edge cases.

- constrains:: [[decisions#The specification formalises the prose]] {strength: must, source: "W3C SCXML 1.0, Appendix D"}

It binds the OpenSpec requirements `step-semantics` *Errata Are Checked Artefacts*.

## W3C IRP test suite

The W3C Implementation Report Plan tests are `.txml` templates using an abstract `conf:` vocabulary, translated per datamodel; some are mandatory, some optional.

- constrains:: [[decisions#Conformance by native IRP and vertep differential]] {strength: must, source: "W3C SCXML IRP"}

It binds the OpenSpec requirements `conformance` *Native IRP Run*, `native-datamodel` *IRP Vocabulary Covered*.

## XML 1.0 and Namespaces

SCXML documents are XML 1.0 with Namespaces in XML; DOCTYPE and external entities are legal XML but unsafe and unneeded for SCXML.

- constrains:: [[decisions#Proven XML subset parser]] {strength: must, source: "W3C XML 1.0 and Namespaces in XML 1.0"}

It binds the OpenSpec requirements `xml` *XML Subset*, `xml` *Hostile Input Rejected*.

## No XML parser in Lean core

The pinned Lean toolchain ships no XML parser; the former `Lean.Data.Xml` is gone and was `partial`.

- constrains:: [[decisions#Proven XML subset parser]] {strength: must, source: "Lean toolchain v4.35.0 contents"}

## Partial definitions are opaque to proofs

A `partial def` in Lean has no usable equations in the logic, so nothing can be proven about what it computes.

- constrains:: [[decisions#Proven XML subset parser]] {strength: must}

It binds the OpenSpec requirements `xml` *Total Parser*.

## Native decide adds an axiom

`native_decide` trusts the compiler through the axiom `Lean.ofReduceBool`, which `#print axioms` reports.

- constrains:: [[decisions#Certificate-based property checking]] {strength: must, source: "Lean 4 reference, native_decide"}

It binds the OpenSpec requirements `verification-hygiene` *Axiom Hygiene*.

## Macrosteps can diverge

An SCXML macrostep can run forever through a cycle of eventless transitions or raised internal events, so a total Lean function cannot simply run it to completion.

- constrains:: [[decisions#Relational spec, verified interpreter and termination certificate]] {strength: must, source: "W3C SCXML 1.0, 3.13"}

## vertep journals must replay

vertep promises that a journal replays to the same states; changing the semantics its charts run under would break existing journals.

- constrains:: [[decisions#Errata are variants and part of chart identity]] {strength: must, source: "vertep README and decisions"}

It binds the OpenSpec requirements `conformance` *vertep Migration Gate*.

## vertep-lean builds without Mathlib

vertep-lean depends only on Lean core, `Std` and LeanRDF, so anything it depends on must not bring Mathlib or Batteries.

- constrains:: [[decisions#Lean core and Std only]] {strength: must, source: "vertep/lean/vertep-lean/lake-manifest.json"}
