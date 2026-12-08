# Spec Delta

## MODIFIED Requirements

### Requirement: Native Values And Expressions
`Harel.Native` SHALL define a 6-constructor value type (null representing absence, Boolean, integer, string, list and record), an expression language over it (literals, data locations, record fields, list indexing, arithmetic, comparison, Boolean connectives, string concatenation, list construction/length, `_event` fields, `_sessionid`, `_name`, `_ioprocessors`, and `In()`), a total evaluator returning `Except DmError Value`, and a `LawfulDmCodec Native` instance.

#### Scenario: Run-time type error
- **WHEN** an untyped chart evaluates `"a" + 1`
- **THEN** the evaluator returns an error, and the step raises `error.execution`

### Requirement: Static Type System
`Harel.Native` SHALL define static types (null, Boolean, integer, string, list, record, nullable `τ?` admitting `null` or `τ`, and the dynamic type), typing judgements for expressions, conditions and executable content, type declarations for `<data>` items, and a decidable checker. It SHALL prove that the checker decides the typing judgement.

Theorem: `Harel.Native.Typing.check_iff`

#### Scenario: Ill-typed assignment
- **WHEN** a data item declared `Int` is assigned a string expression
- **THEN** the checker rejects the chart and names the assignment
