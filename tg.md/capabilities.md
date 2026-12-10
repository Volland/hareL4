---
type: Capability
status: draft
openspec: [chart-model, step-semantics, termination, datamodel, native-datamodel, system-layer, xml, scxml-format, property-checking, authoring, conformance, verification-hygiene]
---
# Capabilities

Every hareL4 capability, the Lean library that owns it, the milestone that delivers it, and its OpenSpec spec under `openspec/specs/<name>/`.

## Chart model

The chart IR generic over a datamodel, foreign-only `WFXml` extensions, `WellFormed` (`NCName` ids) with its proven decider, and `WFChart` with `Fin n` tables and canonical state sets. Library `Harel.Core`, milestone [[roadmap#M0 Core]]. OpenSpec: `chart-model`.

Delivered by change `m0-chart-model`: `Harel.Core.Chart`, `Harel.Core.Tree`, `Harel.Core.WellFormed` and `Harel.Core.Compiled`; the layout is [[decisions#Preorder intervals for the state tree]].

## Step semantics

The relational spec (factored guard evaluation, DAG-kernel optimal sets), variants, per-flag errata, fuel-taking interpreter, legality, determinism and three-tier enabled events. Library `Harel.Core`, milestone [[roadmap#M0 Core]]. OpenSpec: `step-semantics`.

Delivered by change `m0-step-semantics`: `Harel.Core.Select`, `Optimal`, `Plan`, `Step`, `Sound`, `Enabled`, `Declared`, `Errata` and `Legal`. The design is in [[decisions#Fuel counts stabilisation steps]], [[decisions#Transition domains computed once per microstep]] and [[decisions#Errata checked by kernel evaluation]]. Change `m4-native-types` added `Harel.Core.Invariant` ([[decisions#Macrostep invariants from per-construct obligations]]); change `m5-termination-check` split its obligations ([[decisions#Step obligations apart from macrostep obligations]]) and added `Harel.Core.Run`. Change `m6-rebase-support` added the budgeted traced macrostep ([[decisions#Budgeted traced macrostep]]), `Interp.cancel` with `Spec.Cancel` ([[decisions#Session cancellation in the core]]) and vertep's `<invoke>` evaluation order ([[decisions#Invoke evaluates every attribute before failing]]); change `m6-raw-inline-text` passes a lone inline text node on raw, and `m6-raw-inline-whitespace` keeps its whitespace ([[decisions#Markup values kept as XML fragments]]).

## Termination

The full-internal-causal-graph termination certificate and fuel-free `startTotal` and `macrostepTotal` on arbitrary snapshots. Library `Harel.Termination`, milestone [[roadmap#M5 Termination and checking]]. OpenSpec: `termination`.

Delivered by change `m5-termination-check`: `Harel.Termination.Producers`, `Cert`, `Sound` and `Total`. The design is in [[decisions#Termination by ranked internal events]].

## Datamodel

The `Store`-threading datamodel interface, `DmCodec`, errors as events, `In()` in the core, Null, and Tape with fault latching outside `DmError`. Libraries `Harel.Core` and `Harel.Tape`, milestones [[roadmap#M0 Core]] and [[roadmap#M2 Tape and vertep differential]]. OpenSpec: `datamodel`.

Change `m0-datamodel` delivered the M0 part: the interface in `Harel.Core.Datamodel`, errors as events in `execBlock` and `firstEnabled`, `In()` in `ctxOf`, and `Harel.Core.Null`. Change `m2-tape-differential` delivered the rest:

- `Harel.Tape`, with replay and `step_deterministic`;
- failing operations now return their store.

The design is in [[decisions#Failing datamodel operations return their store]] and [[decisions#Tape speaks hareL4's requests and the oracle translates]].

## Native datamodel

hareL4's 6-value expression language (`null` absence), `LawfulDmCodec`, IRP vocabulary coverage, static types (`nullable τ`), typed event payloads and soundness. Library `Harel.Native`, milestones [[roadmap#M3 Native, system and IRP]] and [[roadmap#M4 Types]]. OpenSpec: `native-datamodel`.

Change `m3-native-datamodel` delivered the dynamic part: `Harel.Native.Value`, `Syntax` and `Eval`, the `Native` datamodel and its codec named `native` ([[decisions#Native expressions keep their source]]). Change `m4-native-types` delivered the static part: `Harel.Native.Types`, `Typing`, `Check` and `Soundness`, with the checker `check` and the theorems `check_iff`, `macrostep_sound`, `store_preserved` and `events_conform` ([[decisions#Type faults and value faults]]).

## System layer

Relational and fuel-bounded system steps: logical clock, timers, routing, cancel and per-instance `<invoke type="scxml">` child sessions. Library `Harel.System`, milestone [[roadmap#M3 Native, system and IRP]]. OpenSpec: `system-layer`.

Change `m3-system-layer` delivered it:

- `Harel.System.State` holds the session tree, the timers and the trace, with the relational `SystemStep` and the executable `step` and `run`.
- `Harel.System.Theorems` proves `step_sound`, `step_legal`, `cancelled_never_delivered`, `doneInvoke_at_most_once` and `no_done_after_cancel`.

The proofs rest on [[decisions#System changes go through guarded primitives]], and unreachable targets follow [[decisions#Unreachable targets fail inside the macrostep]].

## XML

The total, proven parser and printer for the SCXML subset of XML 1.0, with decidable `WFXml` and `parse_print`. Library `Harel.Xml`, milestone [[roadmap#M1 XML and SCXML]]. OpenSpec: `xml`.

Delivered by change `m1-xml`: `Harel.Xml.Basic`, `Print`, `Parse` and `RoundTrip`. The design is in [[decisions#Normal-form print binds namespaces locally]] and [[decisions#Parser loops bounded by input length]].

## SCXML format

SCXML import and export over `[DmCodec D]`, the `harel:variant` attribute, the proven `LawfulDmCodec` round trip and `scxml_file%`. Library `Harel.Scxml`, milestone [[roadmap#M1 XML and SCXML]]. OpenSpec: `scxml-format`.

Delivered by change `m1-scxml-format`: `Harel.Scxml.Basic`, `Export`, `Import`, `Parse`, `RoundTrip` and `File`. The design is in [[decisions#Round trip holds for exportable charts]], [[decisions#Import fuel is the element count]] and [[decisions#scxml_file% reflects the imported chart]]. Change `m2-inline-markup` added markup values in `<content>`, `<data>` and `<assign>` ([[decisions#Markup values kept as XML fragments]]). Tape import arrived with M2; Native import arrives with M3. `harel-irp --normalise` imports, exports and imports again every IRP document and the example corpus (change `m6-trace-gaps`).

## Property checking

The property language, finite-state checker and kernel-checked verifiers over fuel-carrying bucketed certificates. Library `Harel.Check`, milestone [[roadmap#M5 Termination and checking]]. OpenSpec: `property-checking`.

Delivered by change `m5-termination-check`: `Harel.Check.Props`, `Sound` and `Checker`, with the example charts in `Tests/Check.lean`. The design is in [[decisions#Certificates rebuild the invariant in the kernel]].

## Authoring

Structure literals with `wf!` and the `statechart` DSL. Library `Harel.Dsl`, milestone [[roadmap#M6 DSL and vertep rebase]]. OpenSpec: `authoring`.

Delivered by change `m6-authoring`:

- `Harel.Dsl.Wf`: `wf!` and `wfFailures`;
- `Syntax` and `Elab`: the `statechart` command;
- `Export`: `exportable`, proven sound for SCXML export;
- `Reflect`: `ReflectDm Native`.

The design is in [[decisions#statechart elaborates to checked declarations]] and [[decisions#Dsl sits on Scxml]]. `Tests/Dsl.lean` has typed charts run through the interpreter and the error positions.

## Conformance

The native IRP run with its manifest, the `harel-oracle` differential tool and the vertep migration gate. Library `Harel.Conformance`, milestones [[roadmap#M2 Tape and vertep differential]] and [[roadmap#M3 Native, system and IRP]]. OpenSpec: `conformance`.

Change `m2-tape-differential` delivered `harel-oracle` and its format in `docs/harel-oracle.md`. It replays vertep's recorded corpus in `Tests/oracle/` and agrees with it, which passes the migration gate. The traced interpreter it relies on is [[decisions#Traced interpreter beside the plain one]]. Change `m2-irp-differential` replays vertep's whole recorded IRP suite in `Tests/oracle/irp/` in CI, against a baseline ([[decisions#Whole-suite differential with a baseline]]). 
Change `m3-irp-run` delivered the native IRP run:

- **Corpus:** the W3C IRP tests are in `Tests/irp/`.
- **Run:** `Harel.Conformance.Irp` translates them and runs them as systems. `harel-irp` and `lake test` run every applicable test.
- **Manifest:** `Tests/irp/applicability.tsv` explains each test that does not apply, and `scripts/check_irp_manifest.py` checks it.

The translation is [[decisions#IRP conf vocabulary translated in Lean]].

Change `m6-rebase-support` made `harel-oracle` replay under the microstep budget of a run's start record. It writes vertep's `{"budgetExceeded": B, "trace": …}` line for a macrostep that runs out, and replays `Cancel` inputs with `Interp.cancel`.

## Verification hygiene

Theorem-bound requirements, axiom and sorry checks, dependency and toolchain policy, layering and licence. All libraries, from [[roadmap#M0 Core]]. OpenSpec: `verification-hygiene`.

Delivered: `lakefile.lean` and the checks in `scripts/` run by CI.
