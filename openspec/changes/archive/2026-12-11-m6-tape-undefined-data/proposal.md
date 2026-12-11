# Proposal

## Why

The decide differential of the vertep rebase, run through hareL4 0.1.4, found a done event whose `<donedata><content expr>` evaluates to `undefined`. vertep records its data as `Undefined`, which `Harel.Conformance` reads as no data, but the Tape datamodel requested the event with `some undefined`, so the replay latched a tape mismatch.

Milestone: m6 (vertep rebase, stage 2). Design rules touched: none.

## What Changes

- The Tape datamodel requests an event whose data is `undefined` as an event without data.
- *Tape Event Data* is a new requirement with the scenario *Undefined event data is no data*.

## Impact

- Requirements: [[openspec:datamodel#Tape Event Data]] (added).
- tg.md: [[decisions#Tape speaks hareL4's requests and the oracle translates]].
- vertep `hareL4-rebase` task 2.6 requires the release, hareL4 0.1.5.
