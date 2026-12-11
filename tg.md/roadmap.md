---
type: Change
status: proposed
---
# Roadmap

hareL4 is delivered in seven milestones, each split into one OpenSpec change per capability; the vertep differential (M2) comes before native conformance (M3).

A milestone's changes are named `<milestone>-<capability>`, such as `m0-verification-hygiene` and `m0-chart-model`. Each is archived, committed and pushed when its capability is done, and adds the capability to `scripts/delivered-capabilities.txt` so CI binds its theorems.

```mermaid
flowchart LR
    M0["M0 Core<br/>m0-core"] --> M1["M1 XML and SCXML<br/>m1-scxml"]
    M1 --> M2["M2 Tape and vertep differential<br/>m2-tape-differential"]
    M2 --> M3["M3 Native, system and IRP<br/>m3-native-system-irp"]
    M3 --> M4["M4 Types<br/>m4-native-types"]
    M3 --> M5["M5 Termination and checking<br/>m5-termination-check"]
    M4 --> M5
    M4 --> M6["M6 DSL and vertep rebase<br/>m6-dsl-vertep-rebase"]
```

## M0 Core

Chart IR, `WellFormed` with its proven decider, `WFChart`, the datamodel interface with Null, the relational specification, variants, the interpreter and its structural theorems.

Exit: interpreter soundness and completeness, legal configurations, selection, determinism and enabled events are proven, and CI runs the theorem and axiom checks. OpenSpec changes `m0-verification-hygiene` (delivered), `m0-chart-model` (delivered), `m0-step-semantics` (delivered) and `m0-datamodel` (delivered; its Tape part is in M2).

## M1 XML and SCXML

The proven XML subset parser and printer, SCXML import and export with the `harel:variant` attribute, the proven round trip, and `scxml_file%`.

Exit: `Harel.Scxml.parse_print` is proven and every IRP null-datamodel chart parses. OpenSpec changes `m1-xml` (delivered) and `m1-scxml-format` (delivered; the IRP parse check runs with M3).

## M2 Tape and vertep differential

The Tape datamodel and `harel-oracle`, with vertep exporting SCXML and records for it; this is the first vertep migration checkpoint.

Exit: hareL4 under `appendixD` agrees with vertep's Rust core on vertep's trace corpus, every difference resolved or recorded as an erratum. OpenSpec changes `m2-tape-differential`, `m2-irp-differential` and `m2-inline-markup` (delivered). Over vertep's whole recorded IRP suite, 356 of 405 documents agree. The other 49 are in a baseline: 32 documents vertep rejects and 17 where vertep's host loads content or raises `error.communication` that hareL4 leaves to its system layer; the native IRP run covers those ([[decisions#Whole-suite differential with a baseline]]).

## M3 Native, system and IRP

The dynamic Native datamodel, the system layer and the native IRP runner with its manifest.

Exit: every applicable mandatory IRP test passes in Lean. OpenSpec changes `m3-native-datamodel`, `m3-system-layer` and `m3-irp-run` (delivered).

Of the 231 IRP tests, 161 apply and all pass: 159 mandatory and 2 optional. The 8 mandatory tests left out are manual ones ([[decisions#IRP conf vocabulary translated in Lean]]).

## M4 Types

Static types for data items, typed event payloads and the soundness theorems.

Exit: the soundness theorems are proven and instantiate vertep-lean's `TypedStepSoundness` hook. OpenSpec change `m4-native-types` (delivered).

`Harel.Native.Typing.macrostep_sound` proves that a macrostep of a well-typed chart keeps a session typed, and `macrostep_sound_interp` states the same for the interpreter, in the shape of the hook. The proof rests on [[decisions#Macrostep invariants from per-construct obligations]] and [[decisions#Type faults and value faults]].

## M5 Termination and checking

The termination certificate, `macrostepTotal`, the property language, the checker and the certificate verifiers.

Exit: example charts carry kernel-checked invariant and unreachability theorems with only the three allowed axioms. OpenSpec change `m5-termination-check` (delivered).

## M6 DSL and vertep rebase

The `statechart` DSL and the rebase of vertep-lean onto hareL4.

Exit: vertep-lean's chart IR, WellFormed, step and selection modules are deleted and replaced by imports of hareL4. OpenSpec change `m6-authoring` (delivered) for the DSL. The rebase is the change `hareL4-rebase` in the vertep repository, staged behind a bridge ([[decisions#vertep rebase staged behind a bridge]]).

Stage 1 of the rebase is done: vertep-lean builds on Lean 4.36.0 and requires hareL4. Stage 2 is under way. The bridge translates vertep's charts, and vertep's IRP suite replays through hareL4 with 374 variants agreeing and 12 host-boundary differences in a baseline. Its generated-chart differential found the late-binding `declare` fixed in [[decisions#Data declared before initial values]]. It still has open differences, the first being the evaluation order of a failing `<invoke>`.

On 2026-12-10 the differences became four decisions. hareL4 adds three things in one change, `m6-rebase-support`: [[decisions#Invoke evaluates every attribute before failing]], [[decisions#Budgeted traced macrostep]] and [[decisions#Session cancellation in the core]]. vertep's validator adopts hareL4's rules ([[decisions#vertep adopts hareL4's well-formedness]]).

Change `m6-rebase-support` is implemented. `<invoke>` evaluates in vertep's order, `macrostepB` stops at the microstep budget with the partial macrostep, `cancel` ends a session, and `harel-oracle` writes `budgetExceeded` lines and replays `Cancel` inputs. vertep's side (task 2.6) can pin the release that carries it and drop its cancel and budget exclusions.

`m6-rebase-support` shipped as 0.1.2. With vertep pinned to it, the generated differential found two more differences. An empty `<donedata><content/>` is a bridge fix, since vertep makes no request for it. An inline `<invoke>` body that is not markup is raw in vertep and was escaped in hareL4; change `m6-raw-inline-text` passes a lone text node on raw (0.1.3, see [[decisions#Markup values kept as XML fragments]]).

With vertep pinned to 0.1.3, the decide differential found one more: an inline `<invoke>` body that is not markup keeps its surrounding whitespace in vertep, and `markupText` trimmed it. Change `m6-raw-inline-whitespace` passes a lone text node untrimmed (0.1.4).

With vertep pinned to 0.1.4, the decide differential found a done event whose `<donedata>` evaluates to `undefined`: vertep records no data and the Tape requested `some undefined`. Change `m6-tape-undefined-data` requests it without data (0.1.5). Inline markup that hareL4 writes again (`&gt;`, prefixes) is an erratum on the vertep side, recorded as R9 of `hareL4-rebase`.

With vertep pinned to 0.1.5, the generated differential found that a failing `<invoke>` part followed by a successful call raises the generic message in vertep. Change `m6-invoke-last-call-error` raises the error of the most recent call (0.1.6).
