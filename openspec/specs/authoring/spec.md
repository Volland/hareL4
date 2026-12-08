# authoring Specification

## Purpose
Gives three ways to write a chart in Lean, all producing a `WFChart`: structure literals, SCXML files at compile time (see scxml-format), and a `statechart` syntax.

## Requirements

### Requirement: Structure Literals
A chart SHALL be writable as an ordinary Lean term of `Chart D`, and turned into a `WFChart` by a macro that discharges `WellFormed` with `decide` using the proven decision procedure.

#### Scenario: Literal chart
- **WHEN** a user writes a `Chart Null` literal and applies `wf!`
- **THEN** the result is a `WFChart Null` when the chart is well formed, and an elaboration error naming the failed rule otherwise

### Requirement: Statechart Syntax
`Harel.Dsl` SHALL provide a `statechart` command whose syntax follows SCXML's structure (`state`, `parallel`, `final`, `history`, `initial`, `on <event> [<cond>] / <actions> → <target>`, `entry`, `exit`, `data`, event signatures), over the Native datamodel with its types. It SHALL elaborate to a `WFChart` constant, type-check it, and report errors at the source position of the offending element.

#### Scenario: Typed DSL chart
- **WHEN** a user writes `statechart order where event pay : {amount : Int} ...` with a guard on `_event.data.amount`
- **THEN** it elaborates to a type-checked `WFChart Native`

#### Scenario: Error position
- **WHEN** a transition in the DSL targets an undeclared state
- **THEN** the error is reported at that transition's target

### Requirement: Surfaces Agree
Each DSL chart SHALL export to SCXML and import back to the same chart.

#### Scenario: DSL to SCXML
- **WHEN** a DSL chart is exported and imported
- **THEN** the imported chart equals the DSL chart
