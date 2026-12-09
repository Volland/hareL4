import Harel.Check.Sound
import Harel.Native

/-!
# The checker

Compiled code that finds certificates, and says why when it cannot: stabilisation that runs
out of fuel (with the events that lead there), a state space that does not close within the
round budget, a property that fails (with a counterexample trace), or, for a Native chart, the
data item whose type is unbounded. A certificate it returns is checked by the kernel with the
verifiers of `Harel.Check.Sound`.
-/

namespace Harel.Check

open Harel.Core

variable {D : Datamodel} [DecidableEq D.Store] [DecidableEq D.Val]

section
variable (v : Variant) (c : WFChart D) (env : List (Event D.Val))

/-- A refusal, readable. -/
def Stop.describe : Stop → String
  | .diverges evs => s!"stabilisation does not end after the events {evs}"
  | .unbounded _ n => s!"the state space does not close within the round budget ({n} snapshots so far)"

/-- How many rounds exploration takes, or why it stops. -/
def depthFrom (fuel : Nat) : Nat → Nat → Inv D c.n → List (Snapshot D c.n × List (Event D.Val)) →
    Except Stop Nat
  | d, _, _, [] => .ok d
  | _, 0, I, _ => .error (.unbounded 0 I.all.length)
  | d, k + 1, I, frontier =>
    match round v c env fuel I frontier [] with
    | .ok (I, next) => depthFrom fuel (d + 1) k I next
    | .error e => .error e

/-- The first snapshot satisfying `p` breadth-first, with the events that reach it. -/
def searchFrom (fuel : Nat) (p : Snapshot D c.n → Bool) : Nat → Inv D c.n →
    List (Snapshot D c.n × List (Event D.Val)) → Option (List (Event D.Val))
  | _, _, [] => none
  | k, I, frontier =>
    match frontier.find? (fun x => p x.1) with
    | some (_, tr) => some tr.reverse
    | none =>
      match k with
      | 0 => none
      | k + 1 =>
        match round v c env fuel I frontier [] with
        | .ok (I, next) => searchFrom fuel p k I next
        | .error _ => none

/-- A witness that some reachable snapshot satisfies `p`, if one is found within the bounds. -/
def findWitness (p : Snapshot D c.n → Bool) (fuel := 64) (rounds := 1000) :
    Option (Witness D.Val) :=
  match Interp.start fuel v c with
  | .outOfFuel => none
  | .ok s₀ _ =>
    (searchFrom v c env fuel p rounds ((Inv.empty c.n).insert s₀) [(s₀, [])]).map (⟨fuel, ·⟩)

/-- A certificate that the reachable snapshots can be enumerated: the least power-of-two fuel up
to `maxFuel` that suffices, and the rounds exploration takes. -/
def certify (maxFuel := 64) (maxRounds := 1000) : Except String Cert :=
  go 1 maxFuel
where
  go (fuel : Nat) : Nat → Except String Cert
    | 0 => .error "no fuel"
    | k + 1 =>
      let r : Except Stop Nat := match Interp.start fuel v c with
        | .outOfFuel => .error (Stop.diverges [])
        | .ok s₀ _ => depthFrom v c env fuel 0 maxRounds ((Inv.empty c.n).insert s₀) [(s₀, [])]
      match r with
      | .ok d => .ok ⟨fuel, d⟩
      | .error (.diverges evs) =>
        if fuel * 2 ≤ maxFuel then go (fuel * 2) k else .error (Stop.describe (.diverges evs))
      | .error s => .error s.describe

/-- A certificate for `Always p`, or why there is none: a counterexample trace when `p` fails. -/
def proveAlways (p : Snapshot D c.n → Bool) (maxFuel := 64) (maxRounds := 1000) :
    Except String Cert := do
  let cert ← certify v c env maxFuel maxRounds
  match findWitness v c env (fun s => !p s) cert.fuel maxRounds with
  | some w => .error s!"the property fails after the events {w.events.map (·.name)}"
  | none => .ok cert

/-- A certificate for `Unreachable p`. -/
def proveUnreachable (p : Snapshot D c.n → Bool) (maxFuel := 64) (maxRounds := 1000) :
    Except String Cert :=
  proveAlways v c env (fun s => !p s) maxFuel maxRounds

/-- A certificate for `DeadlockFree`. -/
def proveDeadlockFree (maxFuel := 64) (maxRounds := 1000) : Except String Cert :=
  proveAlways v c env (fun s => !s.status.isRunning || env.any (fires v c s)) maxFuel maxRounds

/-- A certificate for `NeverDropped e S`. -/
def proveNeverDropped (e : Event D.Val) (S : Fin c.n) (maxFuel := 64) (maxRounds := 1000) :
    Except String Cert :=
  proveAlways v c env (fun s => !s.status.isRunning || !s.config.mem S || fires v c s e)
    maxFuel maxRounds

end

/-! ## Native charts -/

/-- Whether a Native type has finitely many values. -/
def finiteTy : Native.Ty → Bool
  | .never | .null | .bool => true
  | .opt τ => finiteTy τ
  | .record fs => finiteFields fs
  | .int | .str | .list _ | .any => false
where
  finiteFields : List (String × Native.Ty) → Bool
    | [] => true
    | (_, τ) :: fs => finiteTy τ && finiteFields fs

/-- The first data item of a Native chart whose values are unbounded: undeclared in the
signature, or of a type with infinitely many values. -/
-- @tg: implements:: [[openspec:property-checking#Finite Charts]]
def unboundedItem (T : Native.Sig) (c : WFChart Native.Native) : Option String :=
  ((List.finRange c.n).flatMap fun s => (c.state s).data.map (·.id)).find? fun x =>
    match Native.lookupTy x T.data with
    | some τ => !finiteTy τ
    | none => true

/-- The checker on a Native chart: it names an unbounded data item; finite Native charts are
not yet explored (Native snapshots have no decided equality). -/
def refuseNative (T : Native.Sig) (c : WFChart Native.Native) : String :=
  match unboundedItem T c with
  | some x => s!"data item {x} is unbounded"
  | none => "Native charts are not explored yet: Native snapshots have no decided equality"

end Harel.Check
