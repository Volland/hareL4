# Proposal

## Why

M2 left one item open: a differential over vertep's whole IRP suite ([[roadmap#M2 Tape and vertep differential]]). vertep's conformance host can now record every committed test for `harel-oracle`, so this change runs that differential. Running it showed where hareL4's core disagreed with vertep's Rust core, and each disagreement turned out to be a hareL4 defect against the W3C text, or a host feature that belongs to M3.

Design rules touched (from `openspec/config.yaml`): an effect-pure core; datamodel errors become `error.execution`; core and Std only.

## What Changes

- **Generated ids.**
  - A `<send>` id is `<sessionid>.send.<n>` (`send.<n>` when the session id is empty).
  - An `<invoke>` id is `<state>.<n>`.
  - Sends and invokes have separate counters, numbered from 1. The snapshot holds `sendCount`, `invokeCount` and `sessionid` in place of one id counter.
- **`<send>` order.**
  - A `<send>`'s id is generated, and stored at `idlocation`, before anything else of the `<send>` is evaluated.
  - A later failure raises `error.execution` carrying that id as `sendid`.
  - The events of a send carry the id as `sendid` only when the author gave `id` or `idlocation`. `Effect.send` gains an `exposed` flag.
- **SCXML I/O processor only.** A `<send>` whose type is not the SCXML event I/O processor, or whose target is neither `#_…` nor a URI, raises `error.execution` (W3C 6.2.4).
- **Platform events.**
  - `done.state.<id>` events are of type `platform`.
  - `error.execution` carries the data `{kind: "execution", message}`.
  - Core failures use the message `execution error`.
- **`<data>` initialisation.**
  - Every item is declared unbound first.
  - Initial values are then evaluated and set in document order: all of them under early binding, only the root's under late binding.
  - `<data>` text and `<content>` text are evaluated by the new datamodel operation `evalContent`.
- **Finished invocations.** Binding `done.invoke.<id>` from an invocation removes the invocation, so leaving its state later does not cancel it.
- **Delays.** `parseDelay` accepts a duration with no whole part (`.5s`).
- **Oracle.**
  - The translation covers `<data>` values, `EvalContent`, `ExecScript` and numbers compared by value.
  - `Send` events render their origin.
  - `Invoke` effects render `state`, `content` and `params`.
- **Corpus and gate.**
  - `tools/vertep-records` records vertep's whole committed suite into `Tests/oracle/irp/` (405 documents).
  - `scripts/differential.py --baseline` replays it in CI.
  - 289 documents agree. Each of the other 116 is listed in `Tests/oracle/irp/baseline.tsv` with a category and a reason.

Not in this change: the baseline's M3 categories, which are inline child documents, host-loaded `src`, and `error.communication`. `<assign>` with child content and XML values are left as chart IR extensions.

## Capabilities

### New Capabilities

### Modified Capabilities
- `step-semantics`:
  - *Effect-Pure Session*: separate id counters, and `.5s` delays.
  - New *Generated Identifiers*, *SCXML Event I/O Processor*, *Platform Events* and *Finished Invocations*.
- `datamodel`:
  - *Datamodel Interface*: `evalContent`.
  - *Errors Become Events*: `<data>` declared before values, and error data.
- `conformance`: *vertep Migration Gate* states the corpus, the baseline and its categories.

## Impact

- tg.md sections:
  - [[roadmap#M2 Tape and vertep differential]];
  - [[capabilities#Conformance]];
  - new decisions on generated ids, `<data>` order, the I/O processor and the baseline.
