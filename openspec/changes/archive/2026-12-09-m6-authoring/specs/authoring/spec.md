## MODIFIED Requirements

### Requirement: Statechart Syntax
`Harel.Dsl` SHALL provide a `statechart` command whose syntax follows SCXML's structure (`state`, `parallel`, `final`, `history`, `initial`, `on <event> [<cond>] / <actions> → <target>`, `always`, `entry`, `exit`, `data`, event signatures) over the Native datamodel with its types. Its keywords other than `statechart` SHALL be non-reserved. It SHALL elaborate to a type-checked `WFChart`, reporting errors at the source position of the offending element.

#### Scenario: Typed DSL chart
- **WHEN** a user writes `statechart order where event pay : {amount : Int} ...` with a guard on `_event.data.amount`
- **THEN** it elaborates to a type-checked `WFChart Native`

#### Scenario: Error position
- **WHEN** a transition in the DSL targets an undeclared state
- **THEN** the error is reported at that transition's target

### Requirement: Surfaces Agree
`Harel.Dsl` SHALL define `exportable`, deciding a sufficient condition for SCXML export of charts without extensions or inline markup, and SHALL prove that a chart it accepts comes back from its SCXML text. Each DSL chart SHALL export to SCXML and import back to the same chart.

Theorem: `Harel.Dsl.exportable_sound`
Theorem: `Harel.Dsl.parse_print_of_exportable`

#### Scenario: DSL to SCXML
- **WHEN** a DSL chart is exported and imported
- **THEN** the imported chart equals the DSL chart

## ADDED Requirements

### Requirement: Statechart Declarations
`statechart name where …` SHALL declare `name : WFChart Native`, its signature `name.sig`, the theorem `name.typed : ChartOk name.sig name` and the theorem `name.roundTrip` that the chart comes back from its SCXML text, each proof checked by the kernel with only the allowed axioms.

#### Scenario: Declarations of a chart
- **WHEN** `statechart order where …` elaborates
- **THEN** `order`, `order.sig`, `order.typed` and `order.roundTrip` exist, and the theorems depend only on `propext`, `Quot.sound` and `Classical.choice`
