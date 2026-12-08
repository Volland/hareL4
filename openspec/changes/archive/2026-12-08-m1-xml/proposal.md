# Proposal

## Why

Milestone M1 makes the path from SCXML text to a chart proven end to end. Its first part is the `xml` capability: a total parser and printer for the subset of XML 1.0 with namespaces that SCXML uses, with a proven round trip, so no lexer stays in the trusted base. `m1-scxml-format` builds SCXML import and export on top of it.

Design rules touched (from `openspec/config.yaml`): totality (no `partial`), core and Std only.

## What Changes

- `Harel.Xml.Basic`: `XmlTree` with resolved namespaces, `WFXml` and its decider `wfXml` (`wfXml_iff`).
- `Harel.Xml.Print`: the normal-form printer `print`.
- `Harel.Xml.Parse`: `parse`, a recursive-descent parser whose loops are bounded by the input length. It rejects DOCTYPE declarations, undeclared entities and undeclared prefixes at their byte offsets.
- `Harel.Xml.RoundTrip`: `parse_wf` and `parse_print`.
- `Tests/Xml.lean` verifies every `xml` scenario; `xml` joins `scripts/delivered-capabilities.txt`.

## Capabilities

### New Capabilities

### Modified Capabilities
- `xml`: a *Normal-Form Print* requirement names the form the round trip is about, and *Total Parser* covers derived instances as well as hand-written definitions.

## Impact

- tg.md sections: [[capabilities#XML]], [[decisions#Proven XML subset parser]], new [[decisions#Normal-form print binds namespaces locally]].
