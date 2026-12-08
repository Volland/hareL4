# Spec Delta

## MODIFIED Requirements

### Requirement: XML Round Trip
`Harel.Xml` SHALL define `WFXml : XmlTree → Prop` (valid `NCName`s, legal XML 1.0 characters, non-empty non-adjacent text nodes, unique expanded attribute names, valid namespace bindings) with a Boolean decider `wfXml`, and SHALL prove that `wfXml` decides `WFXml`, `parse` produces `WFXml` trees, and parsing the normal-form print of any `WFXml` tree returns that tree.

Theorem: `Harel.Xml.wfXml_iff`
Theorem: `Harel.Xml.parse_wf`
Theorem: `Harel.Xml.parse_print`

#### Scenario: Round trip
- **WHEN** any `WFXml` `XmlTree` `t` is printed and the text parsed
- **THEN** the parser returns `t`
