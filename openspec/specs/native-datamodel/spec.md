# native-datamodel Specification

## Purpose
Defines hareL4's own datamodel: a small expression language with a total evaluator, dynamically typed at run time, with an optional static type system for data items and event payloads and a soundness theorem for it.

## Requirements

### Requirement: Native Values And Expressions
`Harel.Native` SHALL define a 6-constructor value type (null representing absence, Boolean, integer, string, list and record), an ECMAScript-like expression language over it (literals, data locations, record fields, list indexing, arithmetic, comparison, Boolean connectives, string concatenation, list construction/length, `_event` fields, `_sessionid`, `_name`, `_ioprocessors`, and `In()`), a total evaluator returning `Except DmError Value`, and a `LawfulDmCodec Native` instance.

#### Scenario: Run-time type error
- **WHEN** an untyped chart evaluates `"a" + 1`
- **THEN** the evaluator returns an error, and the step raises `error.execution`

### Requirement: IRP Vocabulary Covered
The Native datamodel SHALL be able to express every `conf:` attribute and element that a mandatory W3C IRP test uses. A test SHALL list the `conf:` names found in the IRP `.txml` corpus and fail when one has no translation to Native.

#### Scenario: New conf name in the corpus
- **WHEN** the IRP corpus is updated and uses a `conf:` name with no Native translation
- **THEN** the vocabulary coverage test fails and names it

### Requirement: Static Type System
`Harel.Native` SHALL define static types (null, Boolean, integer, string, list, record, nullable `τ?` admitting `null` or `τ`, and the dynamic type), typing judgements for expressions, conditions and executable content, type declarations for `<data>` items, and a decidable checker. It SHALL prove that the checker decides the typing judgement.

Theorem: `Harel.Native.Typing.check_iff`

#### Scenario: Ill-typed assignment
- **WHEN** a data item declared `Int` is assigned a string expression
- **THEN** the checker rejects the chart and names the assignment

### Requirement: Typed Event Payloads
A chart SHALL be able to declare an event signature mapping an event name to a payload type, such as `pay : {amount : Int}`. The checker SHALL type `_event.data` in a transition by the signature of the events its descriptor matches, and SHALL check that every raised or sent event with a declared name carries a payload of the declared type.

#### Scenario: Payload field typed
- **WHEN** a transition on `pay` reads `_event.data.amount` and `pay : {amount : Int}` is declared
- **THEN** the field has type `Int` in the condition

#### Scenario: Wrong payload sent
- **WHEN** a chart raises `pay` with payload `{amount := "ten"}`
- **THEN** the checker rejects the chart

### Requirement: Type Soundness
The package SHALL prove that from a store that matches the declared types, and an external event whose payload matches its declared signature, a macrostep of a well-typed chart raises no `error.execution` caused by a type error, leaves a store that matches the declared types, and emits only events whose payloads match their signatures.

Theorem: `Harel.Native.Typing.macrostep_sound`
Theorem: `Harel.Native.Typing.store_preserved`
Theorem: `Harel.Native.Typing.events_conform`

#### Scenario: No type errors at run time
- **WHEN** a well-typed chart takes a macrostep on a well-typed event
- **THEN** no `error.execution` in it is caused by a type mismatch

### Requirement: Untyped Charts Still Run
Charts without type declarations, including every imported SCXML chart that carries none, SHALL run under the dynamic semantics, with every location of the dynamic type.

#### Scenario: Imported chart without types
- **WHEN** an SCXML chart with no type declarations is imported with the Native datamodel
- **THEN** it runs, and type mismatches surface as `error.execution`

### Requirement: vertep Typed Step Hook
The type soundness theorem SHALL be stated so that it instantiates vertep-lean's `TypedStepSoundness` extension point when vertep-lean is rebased onto hareL4.

#### Scenario: Hook filled
- **WHEN** vertep-lean is rebased onto hareL4
- **THEN** its `TypedStepSoundness` instance for typed charts is a corollary of `Harel.Native.Typing.macrostep_sound`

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

### Requirement: Invoke Params Override Data
A Native session started by `<invoke>` SHALL give each `<data>` item named by the invoke's `namelist` or `<param>` the passed value instead of its own initial value (W3C SCXML 6.4.4).

#### Scenario: Param overrides data
- **WHEN** a parent invokes a child with `<param name="Var1" expr="5"/>` and the child declares `<data id="Var1" expr="0"/>`
- **THEN** `Var1` is 5 in the child
