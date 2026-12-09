## MODIFIED Requirements

### Requirement: Native Values And Expressions
`Harel.Native` SHALL define a 6-constructor value type (null representing absence, Boolean, integer, string, list and record), an ECMAScript-like expression language over it (literals, data locations, record fields, list indexing, arithmetic, comparison, Boolean connectives, string concatenation, list construction/length, `_event` fields, `_sessionid`, `_name`, `_ioprocessors`, and `In()`), a total evaluator returning `Except DmError Value`, and a `LawfulDmCodec Native` instance.

#### Scenario: Run-time type error
- **WHEN** an untyped chart evaluates `"a" + 1`
- **THEN** the evaluator returns an error, and the step raises `error.execution`

## ADDED Requirements

### Requirement: Native Codec
The Native codec SHALL be named `native` and SHALL keep each expression and location as its source text with the result of parsing it, so printing returns the source. An expression that does not parse SHALL be imported, and its evaluation SHALL fail with `error.execution`.

#### Scenario: Illegal expression
- **WHEN** a Native chart's `<assign>` has `expr="1 +"`
- **THEN** the chart imports, and executing the assignment raises `error.execution`

### Requirement: Native Inline Text
Inline `<content>` and `<data>` text SHALL be the value of the text when it is a constant expression (a number, string, list or record of constants), and otherwise the text as a string with its whitespace normalised.

#### Scenario: Number and string
- **WHEN** inline text is ` 123 `, then `\nthis  is \na string `
- **THEN** the values are the integer 123 and the string `this is a string`
