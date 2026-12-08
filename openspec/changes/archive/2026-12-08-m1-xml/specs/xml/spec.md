## ADDED Requirements

### Requirement: Normal-Form Print
`print` SHALL write each element with a declaration of its default namespace (`xmlns=""` for none) and bind its attributes' namespaces on the element itself to generated prefixes (`xml:` for the XML namespace). Attribute values SHALL be double-quoted, and `&`, `<`, `>` and carriage returns (in attribute values also `"`, tab and line feed) SHALL be written as references.

#### Scenario: Attribute namespace bound locally
- **WHEN** an element with no namespace and an attribute `k="1"` in namespace `v` is printed
- **THEN** the text is `<a xmlns="" xmlns:n="v" n:k="1"/>`

## MODIFIED Requirements

### Requirement: Total Parser
The parser and printer SHALL be total Lean functions defined by structural recursion or recursion on fuel bounded by the input length, with no `partial` or `unsafe` declaration in `Harel.Xml`, derived instances included.

#### Scenario: No partial definitions
- **WHEN** the declarations of `Harel.Xml` are inspected
- **THEN** none is `partial` or `unsafe`
