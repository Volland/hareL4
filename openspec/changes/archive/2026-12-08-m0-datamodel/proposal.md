# Proposal

## Why

The step semantics delivered in `m0-step-semantics` already runs every datamodel operation and handles its errors. This change closes the M0 part of the `datamodel` capability: the interface, errors as events, `In()` answered by the core, and the Null datamodel. Tape and `Harel.Tape.step_deterministic` belong to milestone M2 (`m2-tape-differential`), so `datamodel` joins `scripts/delivered-capabilities.txt` then.

Design rules touched (from `openspec/config.yaml`): 5 (charts generic over a datamodel), 6 (errors as events).

## What Changes

- `Datamodel` gains `bindLoc` (bind a `foreach` item or index, declaring the location) and `locName` (the name a `namelist` location contributes to a payload).
- `@tg: implements::` annotations for *Errors Become Events* (`execBlock`, `firstEnabled`) and *In Predicate Is Native* (`ctxOf`).
- `Tests/Datamodel.lean` verifies *Pure evaluation*, *Failing guard*, *Failing assignment* and *Null chart runs natively*. *In with Tape* needs Tape and is verified in M2.

## Capabilities

### New Capabilities

### Modified Capabilities
- `datamodel`: the interface names `foreach` binding and `namelist` names; a `<data>` initialisation that errors leaves the item declared without a value.

## Impact

- tg.md sections: [[capabilities#Datamodel]], [[decisions#Parametric pure datamodel with errors as events]].
