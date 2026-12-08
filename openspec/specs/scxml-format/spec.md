# scxml-format Specification

## Purpose
Imports W3C SCXML documents into hareL4 charts and exports charts back to SCXML, with a proven round trip, the chart's semantic variant kept in the document, and SCXML files usable as Lean definitions at compile time.

## Requirements

### Requirement: SCXML Import
`Harel.Scxml` SHALL elaborate an `XmlTree` in the SCXML namespace into a `Chart` for a chosen datamodel, applying the defaults of W3C SCXML (initial state when `initial` is absent, transition type external, binding early, generated identifiers for states without `id`) and keeping document order. It SHALL report an error with the source offset for elements or attributes SCXML does not allow, and SHALL keep foreign-namespace attributes and elements as extensions.

#### Scenario: Default initial
- **WHEN** a compound state has no `initial` attribute and no `<initial>` child
- **THEN** its initial state is its first child state in document order

#### Scenario: Foreign element kept
- **WHEN** a `<state>` contains `<vt:decide/>`
- **THEN** the imported state holds it as an extension at its position

### Requirement: Datamodel Selection On Import
The importer SHALL map `datamodel="null"` to the Null datamodel, and SHALL import any other `datamodel` value either into the Tape datamodel (expressions kept as strings) or into the Native datamodel through a caller-supplied expression parser, as the caller chooses.

#### Scenario: ECMAScript chart into Tape
- **WHEN** an SCXML chart with `datamodel="ecmascript"` is imported for the Tape datamodel
- **THEN** each condition, expression and location is kept as its source string

### Requirement: Variant Attribute
The `<scxml>` element SHALL carry the chart's variant as the attribute `harel:variant` in the hareL4 namespace, with values `prose` and `appendixD`. A document without it SHALL import as `prose`. Export SHALL always write it.

#### Scenario: Default variant
- **WHEN** an SCXML document without `harel:variant` is imported
- **THEN** the chart's variant is `prose`

#### Scenario: vertep export
- **WHEN** vertep exports a chart for the hareL4 oracle
- **THEN** the document carries `harel:variant="appendixD"` until vertep moves that chart to `prose`

### Requirement: SCXML Export
`Harel.Scxml` SHALL print a chart to an `XmlTree` and then to SCXML text that a conforming SCXML processor accepts, including extensions at their positions.

#### Scenario: Export accepted
- **WHEN** a well-formed chart is exported
- **THEN** the document conforms to the SCXML schema extended with the hareL4 namespace

### Requirement: SCXML Round Trip
The package SHALL prove that importing an exported well-formed chart returns the chart, extensions and variant included, both from the `XmlTree` and from the text.

Theorem: `Harel.Scxml.elab_print`
Theorem: `Harel.Scxml.parse_print`

#### Scenario: Round trip
- **WHEN** a `WFChart` `c` is exported to text and the text imported
- **THEN** the importer returns `c`

### Requirement: Document Normalisation Tested
Importing a document, exporting it and importing again SHALL give the same chart for every SCXML file of the W3C IRP suite and of the project's example corpus. This direction is tested, not proven, because export normalises whitespace, attribute order, defaults and comments.

#### Scenario: IRP corpus
- **WHEN** each IRP chart is imported, exported and imported again
- **THEN** both imports give equal charts

### Requirement: SCXML Files As Lean Definitions
`Harel.Scxml` SHALL provide a term elaborator `scxml_file% "path"` that reads an SCXML file at compile time, runs the proven parser and importer, decides `WellFormed`, and produces a `WFChart` constant, reporting import and well-formedness errors at the file position.

#### Scenario: Chart from a file
- **WHEN** a Lean file contains `def order : WFChart Null := scxml_file% "order.scxml"`
- **THEN** it compiles when the file is a well-formed null-datamodel chart, and theorems about `order` can be stated and proven
