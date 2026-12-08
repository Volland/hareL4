# Spec Delta

## MODIFIED Requirements

### Requirement: SCXML Import
`Harel.Scxml` SHALL elaborate an `XmlTree` in the SCXML namespace into a `Chart D` via `[DmCodec D]`, applying W3C SCXML defaults (first child initial state when absent, external transition type, early binding, fresh collision-free `NCName` identifiers for anonymous states) in document order. It SHALL report errors with source offsets for disallowed SCXML elements or attributes and keep foreign-namespace nodes as extensions.

#### Scenario: Default initial
- **WHEN** a compound state has no `initial` attribute and no `<initial>` child
- **THEN** its initial state is its first child state in document order

#### Scenario: Foreign element kept
- **WHEN** a `<state>` contains `<vt:decide/>`
- **THEN** the imported state holds it as an extension at its position

### Requirement: SCXML Round Trip
The package SHALL prove that for any `D` with `[DmCodec D] [LawfulDmCodec D]`, exporting a `WFChart D` produces a `WFXml` tree and importing that exported tree or text returns the original chart, extensions and variant included.

Theorem: `Harel.Scxml.print_wfXml`
Theorem: `Harel.Scxml.elab_print`
Theorem: `Harel.Scxml.parse_print`

#### Scenario: Round trip
- **WHEN** a `WFChart` `c` over a lawful datamodel codec is exported to text and the text imported
- **THEN** the importer returns `c`

### Requirement: SCXML Files As Lean Definitions
`Harel.Scxml` SHALL provide a term elaborator `scxml_file% "path"` that reads an SCXML file at compile time, synthesizes `[DmCodec D]` from the expected type `WFChart D`, runs the proven parser and importer, decides `WellFormed`, and produces a `WFChart D` constant, reporting import and well-formedness errors at the file position.

#### Scenario: Chart from a file
- **WHEN** a Lean file contains `def order : WFChart Null := scxml_file% "order.scxml"`
- **THEN** it compiles when the file is a well-formed null-datamodel chart, and theorems about `order` can be stated and proven
