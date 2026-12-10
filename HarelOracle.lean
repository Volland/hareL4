import Harel.Conformance

/-!
# `harel-oracle`

`lake exe harel-oracle --chart CHART.scxml --records RECORDS.jsonl [--out TRACES.jsonl]
[--compare] [--variant prose|appendixD] [--budget N]`

Replays vertep's recorded runs (one JSON record per macrostep) through the Tape datamodel and
writes one trace per record, in vertep's form, to `--out` or standard output. The variant is
`appendixD`, vertep's semantics, unless `--variant` says otherwise; `--budget` is the microstep
budget of a run whose start record gives none (default 10000). With `--compare` it reports the first record whose trace differs.

Exit codes: 0 when every record replays (and, with `--compare`, agrees); 1 when a record fails
or differs; 3 on bad input.
-/

open Lean Harel.Core Harel.Conformance

def argOf (args : List String) (k : String) : Option String :=
  match args.dropWhile (· != k) with
  | _ :: v :: _ => some v
  | _ => none

/-- Write the traces, compare them when asked, and give the exit code. -/
def finish (args : List String) (recs : List Record) (traces : List Json) : IO UInt32 := do
  let out := String.intercalate "\n" (traces.map Json.compress) ++ "\n"
  match argOf args "--out" with
  | some p => IO.FS.writeFile p out
  | none => IO.print out
  let failed := traces.any fun t => (t.getObjVal? "error").toOption.isSome
  if args.contains "--compare" then
    if let some (i, l, r) := firstDifference recs traces then
      IO.eprintln s!"first differing record: {i}\nharel: {l.compress}\nrust: {r.compress}"
      return 1
  return if failed then 1 else 0

def main (args : List String) : IO UInt32 := do
  let some chartPath := argOf args "--chart"
    | IO.eprintln "usage: harel-oracle --chart CHART.scxml --records RECORDS.jsonl [--out TRACES.jsonl] [--compare]"; return 3
  let some recPath := argOf args "--records"
    | IO.eprintln "missing --records"; return 3
  let v ← match argOf args "--variant" with
    | none | some "appendixD" => pure Variant.appendixD
    | some "prose" => pure Variant.prose
    | some x => IO.eprintln s!"unknown variant {x}"; return 3
  let budget := ((argOf args "--budget").bind String.toNat?).getD 10000
  let lines := (← IO.FS.readFile recPath).splitOn "\n" |>.filter (fun (l : String) => l.toList.any fun c => !c.isWhitespace)
  let recs ← match lines.mapM recordOf with
    | .ok rs => pure rs
    | .error m => IO.eprintln s!"{recPath}: {m}"; return 3
  let text ← IO.FS.readFile chartPath
  match oracle budget v text recs with
  | .error m => IO.eprintln s!"{chartPath}: {m}"; return 3
  | .ok traces => finish args recs traces
