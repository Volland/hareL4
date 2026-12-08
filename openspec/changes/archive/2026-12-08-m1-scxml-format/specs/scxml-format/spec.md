## MODIFIED Requirements

### Requirement: SCXML Round Trip
The package SHALL prove that for any `D` with `[DmCodec D] [LawfulDmCodec D]` and any chart `c` satisfying `Harel.Scxml.Exportable`, exporting `c` gives a `WFXml` tree, and importing that tree or its text returns `c`, extensions and variant included.

Theorem: `Harel.Scxml.print_wfXml`
Theorem: `Harel.Scxml.elab_print`
Theorem: `Harel.Scxml.parse_print`

#### Scenario: Round trip
- **WHEN** an exportable chart `c` over a lawful datamodel codec is exported to text and the text imported
- **THEN** the importer returns `c`

#### Scenario: Exportable charts
- **WHEN** a chart's strings, printed expressions and locations are XML text, its event, target, initial and `namelist` lists are white-space-free tokens, its extensions are well-formed foreign XML in canonical order, every `<if>` has a clause, no history state has an `initial` attribute, and its variant is `prose` or `appendixD`
- **THEN** it is `Exportable` and the round trip theorems apply to it

### Requirement: SCXML Files As Lean Definitions
`Harel.Scxml` SHALL provide a term elaborator `scxml_file% "path"`, with the path relative to the Lean file, that:
- reads the SCXML file at compile time;
- synthesizes `[DmCodec D]` and `[ReflectDm D]` from the expected type `WFChart D`;
- runs the proven parser and importer;
- decides `WellFormed`;
- produces a `WFChart D` term whose well-formedness proof is checked by `decide`.

It SHALL report import errors at the file's line and column, and well-formedness errors at the file.

#### Scenario: Chart from a file
- **WHEN** a Lean file contains `def order : WFChart Null := scxml_file% "order.scxml"`
- **THEN** it compiles when the file is a well-formed null-datamodel chart, and theorems about `order` can be stated and proven
