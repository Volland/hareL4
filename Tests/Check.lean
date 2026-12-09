import Harel.Check
import Harel.Scxml

/-! Tests for the `property-checking` capability (milestone M5): example charts whose properties
are kernel-checked theorems. -/

open Harel.Core Harel.Check

namespace CheckTests

def atomic (id : String) (ts : List (Transition Null) := []) : State Null :=
  .mk id .state none ts [] [] [] [] [] none []

def ev (e : String) : Event Null.Val := { name := e, type := .external }

/-- A turnstile: a coin unlocks it, a push locks it again; `broken` has no way in. -/
def turnstile : WFChart Null := ⟨{ states := [
  atomic "locked" [{ events := ["coin"], targets := ["unlocked"] },
    { events := ["push"], targets := ["locked"] }],
  atomic "unlocked" [{ events := ["push"], targets := ["locked"] },
    { events := ["coin"], targets := ["unlocked"] }],
  atomic "broken"] }, by decide⟩

def env : List (Event Null.Val) := [ev "coin", ev "push"]

-- @tg: verifies:: [[openspec:property-checking#Property Language#Unreachable state]]
theorem turnstile_never_broken : Unreachable .prose turnstile env (inState turnstile "broken") :=
  unreachable_sound (cert := ⟨1, 3⟩) (by decide +kernel)

theorem turnstile_always_one :
    Always .prose turnstile env fun s => inState turnstile "locked" s != inState turnstile "unlocked" s :=
  invariant_sound (cert := ⟨1, 3⟩) (by decide +kernel)

theorem turnstile_deadlockFree : DeadlockFree .prose turnstile env :=
  deadlockFree_sound (cert := ⟨1, 3⟩) (by decide +kernel)

theorem turnstile_coin_kept : NeverDropped .prose turnstile env (ev "coin") ⟨1, by decide⟩ :=
  neverDropped_sound (cert := ⟨1, 3⟩) (by decide +kernel)

theorem turnstile_unlocks : Reach .prose turnstile env (inState turnstile "unlocked") :=
  witness_sound (w := ⟨1, [ev "coin"]⟩) (by decide +kernel)

/-- An order: started, paid, authorised or declined, then reviewed and shipped. -/
def order : WFChart Null := ⟨{ states := [
  atomic "idle" [{ events := ["start"], targets := ["cart"] }],
  atomic "cart" [{ events := ["pay"], targets := ["paying"] }],
  atomic "paying" [{ events := ["authorized"], targets := ["review"] },
    { events := ["declined"], targets := ["cart"] }],
  atomic "review" [{ events := ["ship"], targets := ["shipped"] }],
  .mk "shipped" .final none [] [] [] [] [] [] none []] }, by decide⟩

def orderEnv : List (Event Null.Val) :=
  [ev "start", ev "pay", ev "authorized", ev "declined", ev "ship"]

-- @tg: verifies:: [[openspec:property-checking#Certificates#Witness for reachability]]
#guard (findWitness .prose order orderEnv (inState order "review")).map (·.events.map (·.name)) ==
  some ["start", "pay", "authorized"]
theorem order_reviews : Reach .prose order orderEnv (inState order "review") :=
  witness_sound (w := ⟨1, [ev "start", ev "pay", ev "authorized"]⟩) (by decide +kernel)

-- @tg: verifies:: [[openspec:property-checking#Kernel-Checked Certificate Verifiers#Theorem from a certificate]]
#guard (proveAlways .prose order orderEnv fun s => !(inState order "shipped" s && s.status.isRunning)).toOption ==
  some ⟨1, 5⟩
theorem order_shipped_ends :
    Always .prose order orderEnv fun s => !(inState order "shipped" s && s.status.isRunning) :=
  invariant_sound (cert := ⟨1, 5⟩) (by decide +kernel)

/-- info: 'CheckTests.order_shipped_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms order_shipped_ends

/-! Refusals: a failing property, a diverging chart, an unbounded state space, a Native item. -/

#guard match proveAlways .prose order orderEnv (fun s => !inState order "review" s) with
  | .error m => m == "the property fails after the events [start, pay, authorized]"
  | .ok _ => false

-- @tg: verifies:: [[openspec:property-checking#Finite Charts#Diverging chart refused]]
def spin : WFChart Null := ⟨{ states := [
  atomic "s0" [{ events := ["go"], targets := ["a"] }],
  atomic "a" [{ targets := ["b"] }], atomic "b" [{ targets := ["a"] }]] }, by decide⟩
#guard match certify .prose spin [ev "go"] with
  | .error m => m == "stabilisation does not end after the events [go]"
  | .ok _ => false

def ticker : WFChart Null := ⟨{ states := [
  atomic "s0" [{ events := ["tick"], body := [.send
    { event := some (.lit "t"), target := some (.lit "#_parent") }] }]] }, by decide⟩
#guard match certify .prose ticker [ev "tick"] (maxRounds := 20) with
  | .error m => m.startsWith "the state space does not close"
  | .ok _ => false

-- @tg: verifies:: [[openspec:property-checking#Finite Charts#Unbounded integer refused]]
def nativeChart : Option (WFChart Harel.Native.Native) :=
  match Harel.Scxml.parse (D := Harel.Native.Native) ("<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" " ++
      "datamodel=\"native\" initial=\"s0\"><datamodel><data id=\"flag\" expr=\"false\"/>" ++
      "<data id=\"total\" expr=\"0\"/></datamodel><state id=\"s0\"/></scxml>") with
  | .ok c => if h : WellFormed c then some ⟨c, h⟩ else none
  | .error _ => none
#guard nativeChart.map (refuseNative { data := [("flag", .bool), ("total", .int)] }) ==
  some "data item total is unbounded"

/-! The opt-in tier: `native_decide` trusts the compiler, and the axioms say so. -/

-- The tier is used here, outside `Harel/`: every verifier is a Boolean decision, so
-- `native_decide` can discharge it instead of `decide +kernel`.
-- @tg: implements:: [[openspec:property-checking#Opt-In Native Decide Tier]]
-- @tg: verifies:: [[openspec:property-checking#Opt-In Native Decide Tier#Extra axiom visible]]
theorem order_one_state :
    Unreachable .prose order orderEnv fun s => inState order "idle" s && inState order "cart" s :=
  unreachable_sound (cert := ⟨1, 5⟩) (by native_decide)
/--
info: 'CheckTests.order_one_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 order_one_state._native.native_decide.ax_1_1]
-/
#guard_msgs in #print axioms order_one_state
