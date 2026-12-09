# Proposal

## Why

After `m2-irp-differential`, 116 of vertep's 405 recorded IRP documents still did not agree with hareL4. 72 of them did not need M3: hareL4's chart IR could not hold XML markup as a value. That covers inline `<scxml>` child documents in `<invoke><content>`, markup in `<send><content>` and `<data>`, and `<assign>` whose value is its children (W3C SCXML 5.3, 5.4, 6.4). The importer rejected these documents. Closing the gap brings the M2 differential to the M3 boundary ([[roadmap#M2 Tape and vertep differential]]).

Design rules touched (from `openspec/config.yaml`): a datamodel-generic core; a proven SCXML round trip; core and Std only.

## What Changes

- **Chart IR.**
  - `Content` gains `markup (nodes : List XNode)`, for children of which at least one is an element.
  - `Action.assign` takes a `Content` as its value: `expr`, text or markup.
- **Text of markup.**
  - `markupText` writes markup as XML text: an element declares its namespace only where it differs from its parent's, and an empty element is written `<x/>`.
  - The surrounding whitespace is dropped.
  - `<send>`, `<donedata>`, `<data>` and `<assign>` evaluate it through `evalContent`.
- **Invoke content.**
  - `Effect.invoke` carries the content separately from the params.
  - An inline child document is passed on as its text, unevaluated.
- **Import.**
  - Elements inside `<content>` or `<assign>` make the children a markup value.
  - Elements in no namespace inside `<data>` do the same.
  - `<assign>` accepts text children.
- **Export and proofs.**
  - Markup is written back as XML children. `<data>` markup is written inside `<content>`.
  - `parse_print` still holds. `ContentOk`, `DataOk` and `ActionOk` state when markup can be written.
- **Forwarding.** An `autoforward` invocation is not forwarded the `done.invoke` event that reports it finished.
- **Tape.** A recorded declaration with a value also answers an assignment of that value to the same location: vertep records `<data>` initialisation and `<assign>` alike.
- **Oracle.**
  - An `Invoke` effect without a type is rendered with the SCXML processor type.
  - `Invoke` renders its content.
  - `Forward` events render `originverified`.
- **Result.** 356 of 405 documents agree. The baseline keeps 49: 32 documents vertep rejects, and 17 that need M3 (`src` loaded by the host, `error.communication`).

## Capabilities

### New Capabilities

### Modified Capabilities
- `scxml-format`: new *Inline Markup Content*.
- `step-semantics`:
  - new *Assign From Children* and *Inline Child Documents*;
  - *Finished Invocations* adds forwarding.
- `datamodel`: *Datamodel Interface* adds the markup scenario.

## Impact

- tg.md sections:
  - [[roadmap#M2 Tape and vertep differential]];
  - [[decisions#Whole-suite differential with a baseline]];
  - new decision on markup values.
