# chart-model Specification

## Purpose
Defines the hareL4 chart IR for Harel statecharts with SCXML's element set, the `WellFormed` predicate with a proven decision procedure, the `WFChart` subtype that carries well-formedness, and the compiled tables the semantics reads.

## Requirements

### Requirement: Chart IR
`Harel.Core` SHALL define `Chart D`, generic over a datamodel `D`, covering SCXML 1.0 states (atomic, compound, parallel, final, shallow and deep history), transitions, `onentry`, `onexit`, `donedata`, `<data>` with binding mode, executable content and `invoke` with `finalize`. Expressions, locations and conditions SHALL be values of `D`'s types, not strings. External `src` URIs SHALL remain passive metadata resolved outside `Harel.Core`.

#### Scenario: Datamodel-generic chart
- **WHEN** a chart is built over the Null datamodel and the same shape over the Native datamodel
- **THEN** both are values of `Chart D` for their `D`, and the core semantics accepts either

### Requirement: Extensions Preserved
Every IR node that SCXML allows foreign attributes or elements on SHALL carry `extensions : List Extension`, each with a foreign namespace URI (distinct from the SCXML and `harel` namespaces), a local `NCName`, an attribute value or a well-formed `XmlTree` element, and its child position. The core semantics SHALL ignore extensions.

#### Scenario: vertep attribute kept
- **WHEN** a state carries `vt:decide="true"`
- **THEN** the IR node holds an extension with namespace `https://w3id.org/vertep/vt#`, local name `decide` and value `true`

#### Scenario: Semantics ignores extensions
- **WHEN** two charts differ only in their extensions
- **THEN** their macrosteps from equal snapshots on equal events are equal

### Requirement: WellFormed Decision Procedure
`Harel.Core` SHALL define `WellFormed : Chart D → Prop` from W3C SCXML 3 and XML naming rules: unique valid `NCName` state and data identifiers, resolvable targets, legal target sets, legal initial states, well-formed acyclic history defaults, childless finals, and foreign-only well-formed extensions. The package SHALL prove that a Boolean `wellFormed` decides it.

Theorem: `Harel.Core.wellFormed_iff`

#### Scenario: Decider agrees
- **WHEN** `wellFormed c` returns `true`
- **THEN** `WellFormed c` holds, and conversely

#### Scenario: Duplicate identifier rejected
- **WHEN** two states share the identifier `s1`
- **THEN** `wellFormed` returns `false`

### Requirement: WFChart With Compiled Tables
`Harel.Core` SHALL define `WFChart D := {c : Chart D // WellFormed c}`, compile states to `Fin n` tables (parent, children, depth, kind, document-order rank, least common compound ancestor), and represent active and history state sets in canonical `Fin n` order so set equality is `=`. The package SHALL prove that each table agrees with the tree.

Theorem: `Harel.Core.Compiled.parent_spec`
Theorem: `Harel.Core.Compiled.docOrder_spec`
Theorem: `Harel.Core.Compiled.lcca_spec`

#### Scenario: Parent table
- **WHEN** state `s` is a child of state `p` in the tree
- **THEN** the compiled parent of `s` is `p`

#### Scenario: Public API takes WFChart
- **WHEN** a caller steps a chart through the public API
- **THEN** the API requires a `WFChart`, and only the parser and printer handle raw `Chart`

### Requirement: Chart Identity Includes Variant
A chart SHALL carry the semantic `Variant` it is meant to run under (see step-semantics), and two charts that differ only in their variant SHALL be different charts.

#### Scenario: Variant distinguishes charts
- **WHEN** two charts are equal except that one has variant `prose` and the other `appendixD`
- **THEN** they are not equal as `Chart` values

### Requirement: History Default Targets
`WellFormed` SHALL require that a history state, placed below a non-root state, has exactly one transition, with no event and no condition, whose targets are non-history states: children of its parent for shallow history and descendants of its parent for deep history. History defaults are therefore acyclic.

#### Scenario: History default to a history state
- **WHEN** a history state's default transition targets another history state
- **THEN** `wellFormed` returns `false`

#### Scenario: Shallow default below the parent
- **WHEN** a shallow history state's default targets a grandchild of its parent
- **THEN** `wellFormed` returns `false`, while the same default on a deep history state is accepted
