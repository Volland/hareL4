# Proposal

## Why

Milestone M2 checks hareL4's semantics against vertep's Rust core before the Native datamodel exists ([[decisions#vertep differential before native IRP]]). It needs three things:
- a datamodel whose answers come from a recording (Tape);
- an interpreter that records which transitions each microstep took;
- a tool that replays vertep's recorded runs and compares the traces (`harel-oracle`).

The datamodel interface as delivered in M0 dropped the store when an operation failed. A recorded error answer could then never be consumed from the tape. Failing operations must return their store.

Design rules touched (from `openspec/config.yaml`): pure, total datamodel operations; tape faults never become `error.execution`; core and Std only (`Lean.Data.Json` from the toolchain for the oracle's input).

## What Changes

- **`Harel.Core.Datamodel`**
  - Every fallible operation returns `Except DmError α × Store`: a failing operation still returns its store.
  - `ReadOnlyCond` becomes `(D.evalCond s ctx e).2 = s`.
  - `Exec`, `Select`, `Plan`, `Null` and the test datamodels are adapted. No theorem changed.
- **`Harel.Core.Trace`**
  - `startT` and `macrostepT` record each microstep's event and the transitions it took. `startT` starts from a given datamodel store.
  - `startT_plain` and `macrostepT_plain` prove they compute what `start` and `macrostep` do.
- **`Harel.Tape`**: `Tape lang`, `replayStart`/`replayStep` and `step_deterministic`.
  - **Values:** values are JSON-like `TVal`, plus `sym e` for an expression whose value the recording does not name.
  - **Requests:** a request is `cond`, `expr`, `read`, `assign`, `bindLoc`, `declare` or `event`.
  - **Faults:** a missing or different entry, or an ill-fitting answer, latches a `Fault`, and replay reports it. An entry left unread is also a replay error.
  - **`In('id')`:** the core answers `In('id')` conditions, and they take no entry.
- **`Harel.Conformance`**
  - Reads vertep's oracle records and translates vertep's requests into Tape requests.
  - Replays the records and writes traces in vertep's form.
  - `lake exe harel-oracle` (`HarelOracle.lean`) runs it. `docs/harel-oracle.md` documents the format.
- **Tests**
  - `Tests/Tape.lean` covers every Tape scenario, plus importing an ECMAScript chart into Tape.
  - `Tests/Oracle.lean` replays vertep's corpus (`Tests/oracle/`: IRP 144 ECMAScript, IRP 436 null) and checks agreement under `appendixD`. It also checks that a changed trace is reported.
- **Delivered capabilities:** `datamodel` joins `scripts/delivered-capabilities.txt`. `conformance` is not added: its native IRP run arrives with M3.

Not in this change:

- **Native selection on import** arrives with `m3-native-system-irp`.
- **The native IRP run and manifest** arrive with M3.
- **A differential over the whole IRP suite** needs vertep's conformance host to write records for `harel-oracle`, which has to be done in vertep.

## Capabilities

### New Capabilities

### Modified Capabilities
- `datamodel`:
  - *Datamodel Interface*: failing operations return their store.
  - *Tape Datamodel*: per-language codec, `In` taking no entry, symbolic values, error answers consumed.
- `step-semantics`: new *Traced Interpreter*.
- `conformance`: *Differential Oracle* states the variant, the request translation and the format document.

## Impact

- tg.md sections:
  - [[capabilities#Datamodel]];
  - [[capabilities#Conformance]];
  - [[roadmap#M2 Tape and vertep differential]];
  - new [[decisions#Failing datamodel operations return their store]];
  - new [[decisions#Tape speaks hareL4's requests and the oracle translates]];
  - new [[decisions#Traced interpreter beside the plain one]].
