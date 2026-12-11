# Proposal

## Why

The generated differential of the vertep rebase, run through hareL4 0.1.5, found `<invoke typeexpr="" namelist="b5"/>`: `typeexpr` fails, the `namelist` read succeeds, and vertep raises `error.execution` with the generic message, while hareL4 raised it with the error of `typeexpr`. vertep's `last_error` is replaced by every datamodel call, so only the most recent call's error is reported.

Milestone: m6 (vertep rebase, stage 2). Design rules touched: none.

## What Changes

- `evalInvoke` raises the error of the most recent datamodel call when that call failed, and the generic `execution error` when a later call succeeded.
- A new requirement *Invoke Error Message* states it, with two scenarios.

## Impact

- Requirements: [[openspec:step-semantics#Invoke Error Message]] (added).
- tg.md: [[decisions#Invoke evaluates every attribute before failing]].
- vertep `hareL4-rebase` task 2.5 requires the release, hareL4 0.1.6.
