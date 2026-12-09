import Harel.Conformance

/-!
# `harel-irp`

`lake exe harel-irp [DIR] [--all | --vocab]`

Runs the W3C IRP suite in `DIR` (default `Tests/irp`) natively: each test of `raw/<id>/` is
translated to the Native datamodel and run as a system.

- By default it runs every test `applicability.tsv` marks applicable, and fails if any fails.
- `--all` runs every test and prints the verdicts, applicable or not.
- `--vocab` checks that every `conf:` name a mandatory test uses has a Native translation.

Exit codes: 0 when everything passes; 1 when a test fails or a name has no translation; 3 on bad
input.
-/

open Harel.Conformance.Irp

/-- One row of `applicability.tsv`: id, `mandatory` or `optional`, `yes` or `no`, reason. -/
structure Row where
  id : String
  status : String
  applies : Bool
  reason : String

def readRows (dir : System.FilePath) : IO (List Row) := do
  let text ← IO.FS.readFile (dir / "applicability.tsv")
  let lines := (text.splitOn "\n").filter fun l => !l.isEmpty && !l.startsWith "#"
  return lines.filterMap fun l =>
    match l.splitOn "\t" with
    | id :: st :: ap :: rest => some ⟨id, st, ap == "yes", "\t".intercalate rest⟩
    | _ => none

/-- The text files of test `id`, by name; a file that is not UTF-8 is left out. -/
def filesOf (dir : System.FilePath) (id : String) : IO (List (String × String)) := do
  let entries ← (dir / "raw" / id).readDir
  let files ← entries.toList.mapM fun e => do
    return (String.fromUTF8? (← IO.FS.readBinFile e.path)).map (e.fileName, ·)
  return files.filterMap (·)

/-- Whether a file is one of test `id`'s documents: `test<id>.txml`, or `test<id>a.txml` and so
on when the test has several. -/
def isDoc (id n : String) : Bool :=
  n == s!"test{id}.txml" ||
    (n.startsWith s!"test{id}" && n.endsWith ".txml" && n.length == s!"test{id}a.txml".length &&
      ((n.toList.drop s!"test{id}".length).head?.any Char.isLower))

/-- Run every document of test `id`; it passes when all of them do. -/
def runId (dir : System.FilePath) (id : String) : IO Verdict := do
  let files ← filesOf dir id
  let docs := (files.filter (isDoc id ·.1)).mergeSort (fun a b => a.1 ≤ b.1)
  if docs.isEmpty then return .fail "no test document"
  for (n, text) in docs do
    if let .fail why := runTest files text then return .fail s!"{n}: {why}"
  return .pass

def verdictLine (id : String) : Verdict → String
  | .pass => s!"pass  {id}"
  | .fail why => s!"FAIL  {id}: {why}"

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := (args.find? (!·.startsWith "--")).getD "Tests/irp"
  let rows ← readRows dir
  if rows.isEmpty then IO.eprintln s!"no tests in {dir / "applicability.tsv"}"; return 3
  if args.contains "--vocab" then
    let mut names : List String := []
    for r in rows.filter (·.status == "mandatory") do
      for (n, text) in ← filesOf dir r.id do
        if n.endsWith ".txml" then
          if let .ok t := Harel.Xml.parse text then names := names ++ confNames t
    let distinct := names.foldl (fun acc n => if acc.contains n then acc else acc ++ [n]) []
    let missing := distinct.filter (!known ·)
    IO.println s!"conf: vocabulary of the mandatory tests: {distinct.length} names"
    for n in missing do IO.println s!"no Native translation: conf:{n}"
    return if missing.isEmpty then 0 else 1
  let todo := if args.contains "--all" then rows else rows.filter (·.applies)
  let mut failed := 0
  for r in todo do
    let v ← runId dir r.id
    IO.println (verdictLine r.id v ++ (if r.applies then "" else s!"  (not applicable: {r.reason})"))
    if v != .pass && r.applies then failed := failed + 1
  let passed := (todo.filter (·.applies)).length - failed
  IO.println s!"irp: {passed} of {(todo.filter (·.applies)).length} applicable tests pass"
  return if failed == 0 then 0 else 1
