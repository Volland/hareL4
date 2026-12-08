# xml Specification

## Purpose
Provides a total, proven parser and printer for the subset of XML 1.0 with namespaces that SCXML documents use, so the path from SCXML text to a chart is proven end to end with no trusted lexer.

## Requirements

### Requirement: XML Subset
`Harel.Xml` SHALL parse UTF-8 XML 1.0 documents with an optional XML declaration, elements, attributes, namespace declarations and prefixes, character data, CDATA sections, comments, processing instructions, the five predefined entity references and numeric character references, into an `XmlTree` with namespaces resolved to URIs. Comments and processing instructions SHALL be dropped from the tree.

#### Scenario: Namespaces resolved
- **WHEN** a document declares `xmlns:vt="https://w3id.org/vertep/vt#"` and uses `vt:decide`
- **THEN** the tree holds an attribute with namespace `https://w3id.org/vertep/vt#` and local name `decide`

### Requirement: Hostile Input Rejected
The parser SHALL reject documents with a DOCTYPE declaration, any entity reference other than the five predefined ones, or an undeclared namespace prefix, and SHALL report the byte offset of the first error. It SHALL never fetch external resources.

#### Scenario: Entity expansion refused
- **WHEN** a document contains `<!DOCTYPE x [<!ENTITY a "aaaa">]>`
- **THEN** the parser returns an error at the DOCTYPE's offset

### Requirement: Total Parser
The parser and printer SHALL be total Lean functions defined by structural recursion or recursion on fuel bounded by the input length, with no `partial` or `unsafe` declaration in `Harel.Xml`, derived instances included.

#### Scenario: No partial definitions
- **WHEN** the declarations of `Harel.Xml` are inspected
- **THEN** none is `partial` or `unsafe`

### Requirement: XML Round Trip
`Harel.Xml` SHALL define `WFXml : XmlTree → Prop` (valid `NCName`s, legal XML 1.0 characters, non-empty non-adjacent text nodes, unique expanded attribute names, valid namespace bindings) with a Boolean decider `wfXml`, and SHALL prove that `wfXml` decides `WFXml`, `parse` produces `WFXml` trees, and parsing the normal-form print of any `WFXml` tree returns that tree.

Theorem: `Harel.Xml.wfXml_iff`
Theorem: `Harel.Xml.parse_wf`
Theorem: `Harel.Xml.parse_print`

#### Scenario: Round trip
- **WHEN** any `WFXml` `XmlTree` `t` is printed and the text parsed
- **THEN** the parser returns `t`

### Requirement: Normal-Form Print
`print` SHALL write each element with a declaration of its default namespace (`xmlns=""` for none) and bind its attributes' namespaces on the element itself to generated prefixes (`xml:` for the XML namespace). Attribute values SHALL be double-quoted, and `&`, `<`, `>` and carriage returns (in attribute values also `"`, tab and line feed) SHALL be written as references.

#### Scenario: Attribute namespace bound locally
- **WHEN** an element with no namespace and an attribute `k="1"` in namespace `v` is printed
- **THEN** the text is `<a xmlns="" xmlns:n="v" n:k="1"/>`
