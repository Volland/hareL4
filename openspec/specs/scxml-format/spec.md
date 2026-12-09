# scxml-format Specification

## Purpose
Imports W3C SCXML documents into hareL4 charts and exports charts back to SCXML, with a proven round trip, the chart's semantic variant kept in the document, and SCXML files usable as Lean definitions at compile time.

## Requirements

### Requirement: SCXML Import
`Harel.Scxml` SHALL elaborate an `XmlTree` in the SCXML namespace into a `Chart D` via `[DmCodec D]`, applying W3C SCXML defaults (first child initial state when absent, external transition type, early binding, fresh collision-free `NCName` identifiers for anonymous states) in document order. It SHALL report errors with source offsets for disallowed SCXML elements or attributes and keep foreign-namespace nodes as extensions.

#### Scenario: Default initial
- **WHEN** a compound state has no `initial` attribute and no `<initial>` child
- **THEN** its initial state is its first child state in document order

#### Scenario: Foreign element kept
- **WHEN** a `<state>` contains `<vt:decide/>`
- **THEN** the imported state holds it as an extension at its position

### Requirement: Datamodel Selection On Import
The importer SHALL map `datamodel="null"` to the Null datamodel, SHALL map `datamodel="native"` to the Native datamodel through its codec, and SHALL import any other `datamodel` value into the Tape datamodel (expressions kept as strings) when the caller chooses it.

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

### Requirement: Document Normalisation Tested
Importing a document, exporting it and importing again SHALL give the same chart for every document of the W3C IRP suite that imports with the Native or Null datamodel, which every document of an applicable test SHALL, and for every SCXML file of the project's example corpus. This direction is tested, not proven, because export normalises whitespace, attribute order, defaults and comments.

#### Scenario: IRP corpus
- **WHEN** each IRP chart is imported, exported and imported again
- **THEN** both imports give equal charts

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

### Requirement: Inline Markup Content
Import SHALL read the children of `<content>` and `<assign>` that include an element, and the children of `<data>` that include an element in no namespace, as a markup value (`Content.markup`) holding them as XML fragments. Export SHALL write markup back as XML children, and the round trip SHALL hold for it.

#### Scenario: Inline child document
- **WHEN** an `<invoke>` holds `<content><scxml version="1.0"><final id="f"/></scxml></content>`
- **THEN** its content is markup whose text is `<scxml version="1.0"><final id="f"/></scxml>`

#### Scenario: Markup round trip
- **WHEN** a chart with markup in `<send>` and `<invoke>` content is printed and parsed again
- **THEN** printing the result gives the same document
