# harel-oracle: the differential trace format

`harel-oracle` replays runs that vertep's Rust core recorded, using hareL4's interpreter and the
Tape datamodel, and compares the resulting traces with the recorded ones. This page describes what
a recording must contain, how hareL4 reads it and what it writes back.

```
lake exe harel-oracle --chart CHART.scxml --records RECORDS.jsonl [--out TRACES.jsonl]
                      [--compare] [--variant appendixD|prose] [--budget N]
```

- `--chart`: the SCXML document that was run. hareL4 imports it into the Tape datamodel named by
  its `datamodel` attribute (`null` if the attribute is missing). Expressions and locations are
  kept as their source text.
- `--records`: one JSON record per root-session macrostep, in order. This is vertep's
  `OracleRecord` (`crates/vertep-core/src/tape.rs`).
- `--out`: where to write the traces, one JSON line per record. Without it they go to standard
  output.
- `--compare`: report the first record whose trace differs from the recorded `trace`.
- `--variant`: the semantics to replay under. The default is `appendixD`, which is what vertep
  runs.
- `--budget`: the microstep budget for a run whose start record gives none. A start record's
  `options.microstep_budget` takes precedence. The default is 10000.

Exit codes:
- `0`: every record replayed, and with `--compare`, every trace agreed.
- `1`: a record failed to replay, or a trace differed.
- `3`: bad input.

## Records

Each line is `{"input": …, "tape": […], "trace": …}`. Enums use serde's external tagging: a
variant with no data is a string (`"Unit"`), and any other variant is an object with one key
(`{"Bool": true}`).

### `input`

`input` is one of the following:
- `{"Start": {"info": {"sessionid": …}, …}}` starts the session.
- `{"Step": {"kind": {"Event": EVENT}, …}}` delivers an external event.
- `{"Step": {"kind": "Cancel"}}` cancels the session. hareL4 exits the configuration as when
  the session halts: `onexit` and `CancelInvoke` per state, in exit order. It then evaluates the
  `donedata` and marks the session done.

`EVENT` is `{"name", "type_": "Platform"|"Internal"|"External", "sendid", "origin",
"origintype", "invokeid", "data"}`. The `data` field holds a `VALUE`, and `"Undefined"` means
the event carries no data.

`VALUE` is one of:
- `"Undefined"`
- `"Null"`
- `{"Bool": b}`
- `{"Number": n}`
- `{"String": s}`
- `{"Array": [VALUE…]}`
- `{"Object": [[key, VALUE]…]}`

### `tape`

`tape` lists `{"request": REQUEST, "answer": ANSWER}` entries in the order the Rust core asked
the datamodel. `ANSWER` is one of:
- `"Unit"`
- `{"Bool": b}`
- `{"Value": VALUE}`
- `{"Values": [VALUE…]}`
- `{"Error": {"message": m}}`

hareL4 asks its datamodel slightly different questions, so it translates the requests first:

| vertep request | Tape requests |
|---|---|
| `InitSession`, `SetEnvironment` | none: these belong to the session host |
| `SetEvent EVENT` | bind the event |
| `EvalCond {expr}` where `expr` is exactly `In('id')` | none: the core answers `In` from the configuration |
| `EvalCond {expr}` (any other expression) | a condition |
| `EvalValue {expr}` = x, then `AssignValue {location, value: x}` | a `<data>` initial value: the expression, then the declaration of `location` with x |
| `EvalContent {content}` = x, then `AssignValue {location, value: x}` | the same, for `<data>` given by its text content |
| `EvalValue {expr}` (otherwise) | an expression |
| `Declare {id}` | a declaration with no value (every `<data>` item is first declared unbound) |
| `AssignExpr {location, expr}` | the expression, whose value stands for `expr`, then the assignment; an error answer goes to the assignment |
| `AssignValue {location, value}` (otherwise) | an assignment, such as a generated id stored at `idlocation` |
| `BindVar {name, value}` | a `<foreach>` binding |
| `ForeachItems {array}` | the array expression, answered by its items |
| `EvalContent {content}` (otherwise) | the text of a `<content>` |
| `ExecScript {script}` | the script as an expression; a `Unit` answer is `Undefined` |
| `IsLocation`, `Restore` | no counterpart: the record fails |

Numbers are compared by value: `{"Number": 1.0}` and `{"Number": 1}` are the same value.

vertep records `<data>` initialisation and `<assign>` from children alike (evaluate, then
`AssignValue`), and the translation reads the pair as a declaration. A recorded declaration with a
value therefore also answers an assignment of that value to the same location.

Markup in `<content>`, `<data>` and `<assign>` is asked for as its text, which `markupText` writes
the way vertep reads it from the source: an element declares its namespace only where it differs
from its parent's (`<books xmlns="">` inside SCXML), an element without children is `<x/>`, and the
whitespace around the markup is dropped.

A replayed step must make exactly the translated requests, in order, and read every entry. Each
of these makes the record fail, and the error names the entry's position and both requests:
- a request that differs from the next entry;
- a request made after the tape runs out;
- an answer of the wrong shape;
- an entry left unread.

A tape failure is never turned into SCXML's `error.execution`. An `Error` answer, by contrast,
is an ordinary SCXML runtime error.

## Traces

For each record hareL4 writes:

```json
{"index": 0, "input": {"Start": {"sessionid": "vt0"}},
 "microsteps": [{"event": "foo", "transitions": [{"source": "s0", "index": 0}]}],
 "configuration": ["s1"], "effects": [...], "terminated": false}
```

- **`input`** is the record's input, as recorded.
- **`microsteps`** lists every microstep that took transitions, and every event consumed that
  enabled none (with `transitions: []`). An eventless selection that enables nothing is not
  listed.
  - A transition is named by the `id` of its source state and its position among that state's
    `<transition>` children.
  - The initial transition and default entries are not transitions, so they never appear.
- **`configuration`** is the active state ids in document order, without the `<scxml>` root. It
  is empty once the session has terminated.
- **`effects`** are the step's effects, in order:
  - `Log {label, value}`
  - `Send {sendid, event, target, type_, delay_ms}`. The event has `type_` `External`, `origin`
    `#_scxml_<sessionid>`, `origintype` the SCXML I/O processor's URI, and `sendid` only when the
    author gave `id` or `idlocation`.
  - `Cancel {sendid}`
  - `Invoke {invokeid, type_, src, params, autoforward, state, content}`, where `state` is the
    invoking state, `type_` is `http://www.w3.org/TR/scxml/` when absent, `content` is an inline
    child document's text (`null` without content) and `params` is `"Undefined"` when there are
    none.
  - `CancelInvoke {invokeid}`
  - `Forward {invokeid, event}`, the event with `originverified: false`

  When the session terminates, `SessionDone {data, cancelled}` is added. `cancelled` is `true`
  when a `Cancel` input terminated it.
- **`terminated`** says whether the session terminated in this macrostep.

### The microstep budget

Each macrostep runs under the run's microstep budget `B`, with these charges:
- each microstep that takes transitions, the external event's included;
- each internal event, whether or not it enables a transition.

The entry of the initial configuration, an external event that enables nothing, and an invocation
round are free.

When a charge would exceed `B`, the macrostep stops after the guards of that selection, without
taking its transitions. The record's line is then `{"budgetExceeded": B, "trace": PARTIAL}`, as
vertep writes Rust's `BudgetExceeded { partial }`. `PARTIAL` is the trace up to that point, in the
form above.

The replay is `Interp.macrostepB`. Its theorems `macrostepB_within` and `macrostepB_enough` link
it to the traced interpreter.

A record that fails is written as `{"error": message}`. The next record continues from the last
session that replayed.

Traces are compared as JSON: numbers by value, object keys in any order, and arrays in order.

## What is checked today

`Tests/oracle/irp/` holds vertep's whole recorded IRP corpus: every test of its committed suite,
for every datamodel and start it is run with (405 documents). CI replays it under `appendixD`:

```
lake build harel-oracle
python3 scripts/differential.py Tests/oracle/irp --baseline Tests/oracle/irp/baseline.tsv
```

356 documents agree. Every other document is listed in `baseline.tsv` with its outcome, a
category and the reason. The run fails if a document outside the baseline does not agree, or if
a listed document's outcome changes, so a fix must also remove its baseline line.

| category | documents | why they do not agree |
|---|---|---|
| `vertep-rejected` | 32 | vertep refused the document (the `xpath` datamodel, an unloadable `src`), so there is nothing to replay |
| `host-invoke-src` | 8 | vertep's host loads an `<invoke src>` document into the `Invoke` effect |
| `host-data-src` | 5 | `<data src="file:…">` is loaded by vertep's host |
| `host-communication` | 4 | `error.communication` for an unreachable target comes from the system layer |

The `host-*` documents differ at the boundary between the step and the host: vertep's host does
work there that hareL4 leaves to its system layer, so the Tape records something hareL4 does not
ask for. They are not pending work: the native IRP run passes every mandatory test among them
(226, 239, 242, 276, 496, 521, 552), and 446, 557 and 558 are ECMAScript-only tests outside it.
The rest are documents vertep cannot run. Agreement is
about traces, not about passing the test: hareL4 agrees with vertep on tests that vertep itself
fails.

`tools/vertep-records/` regenerates the corpus from a vertep checkout next to this one
(`../vertep`):

```
cd tools/vertep-records && cargo run --release -- ../../Tests/oracle/irp
```

`Tests/oracle/` also keeps two small recordings (IRP tests 144 with ECMAScript and 436 with the
null datamodel) that `Tests/Oracle.lean` replays on every test run.
