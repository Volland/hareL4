# Proposal

## Why

M3 runs the W3C IRP suite natively in Lean ([[roadmap#M3 Native, system and IRP]]), which needs hareL4's own datamodel. This change delivers its dynamic part: values, expressions, the evaluator and the codec. The static types and their soundness theorems are M4 ([[roadmap#M4 Types]]).

Design rules touched (from `openspec/config.yaml`): pure, total datamodel operations; errors as `error.execution`; core and Std only.

## What Changes

- **`Harel.Native.Value`.** Six constructors: `null`, Boolean, integer, string, list and record. They come with structural equality and a printer in Native syntax.
- **`Harel.Native.Syntax`.** An ECMAScript-like expression syntax:
  - literals, names, `.f`, `[i]`;
  - `In`, `len` and `concat`;
  - `|| && == != < <= > >= in + - * / % ! -`, with `===` and `!==` read as `==` and `!=`.

  Lexing and parsing are total, with fuel. Locations are paths: a name followed by field and index steps.
- **`Harel.Native.Eval`.**
  - **Store:** data items (unbound is `null`), `_event`, `_sessionid` and `_name`. `_ioprocessors` is derived.
  - **Evaluator:** total. Every failure is a `DmError`.
  - **Assignment:** rebuilds nested records and lists. System variables are read-only.
  - **Events:** `_event` has every field, `null` when absent.
  - **Inline text:** a constant expression's value, otherwise the text with its whitespace normalised.
- **`Native`.** The datamodel, with `ReadOnlyCond` (`readOnlyCond`).
- **Codec.**
  - `DmCodec Native` is named `native`. An expression keeps its source and the result of parsing it, so `LawfulDmCodec Native` holds by construction.
  - An expression that does not parse imports, and fails with `error.execution` when it is evaluated (W3C SCXML 5.9).
- **Tests.** `Tests/Native.lean` covers the evaluator and assignment, the run-time type error, inline text and `_event`. It also imports and runs a Native chart.

Not in this change:
- `native-datamodel` is not added to the delivered capabilities, since its typing requirements and theorems are M4.
- *IRP Vocabulary Covered* is delivered with the native IRP run.

## Capabilities

### New Capabilities

### Modified Capabilities
- `native-datamodel`:
  - *Native Values And Expressions* names the syntax.
  - New *Native Codec* and *Native Inline Text*.
- `scxml-format`: *Datamodel Selection On Import* names the Native codec.

## Impact

- tg.md sections:
  - [[capabilities#Native datamodel]];
  - new decision on Native expressions kept with their source.
