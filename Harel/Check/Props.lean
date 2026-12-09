import Harel.Core

/-!
# Properties of a chart under a declared environment

The environment is a finite list of external events. A snapshot is reachable when the chart
starts in it, or when a macrostep on an environment event from a reachable snapshot ends in it
(the relational `Spec.Start` and `Spec.Macrostep`, so no fuel appears in a property). Properties
are about reachable snapshots, which carry the configuration and the data store:
- `Always p`: every reachable snapshot satisfies `p`;
- `Reach p`: some reachable snapshot satisfies `p`; `Unreachable p`: none does;
- `DeadlockFree`: in every reachable running snapshot some environment event fires a transition;
- `NeverDropped e S`: in every reachable running snapshot with `S` active, `e` fires a transition.
-/

namespace Harel.Check

open Harel.Core

variable {D : Datamodel}

/-- The snapshots a chart reaches from its start on events of `env`. -/
-- @tg: implements:: [[openspec:property-checking#Property Language]]
inductive Reachable (v : Variant) (c : WFChart D) (env : List (Event D.Val)) :
    Snapshot D c.n → Prop where
  | start {s effs} : Spec.Start v c s effs → Reachable v c env s
  | step {s e s' effs} : Reachable v c env s → e ∈ env → Spec.Macrostep v c s e s' effs →
      Reachable v c env s'

/-- `p` holds in every reachable snapshot. -/
def Always (v : Variant) (c : WFChart D) (env : List (Event D.Val))
    (p : Snapshot D c.n → Bool) : Prop :=
  ∀ s, Reachable v c env s → p s = true

/-- `p` holds in some reachable snapshot. -/
def Reach (v : Variant) (c : WFChart D) (env : List (Event D.Val))
    (p : Snapshot D c.n → Bool) : Prop :=
  ∃ s, Reachable v c env s ∧ p s = true

/-- `p` holds in no reachable snapshot. -/
def Unreachable (v : Variant) (c : WFChart D) (env : List (Event D.Val))
    (p : Snapshot D c.n → Bool) : Prop :=
  ∀ s, Reachable v c env s → p s = false

/-- The machine an external event's microstep starts from: the event bound, `<finalize>` and
forwarding run. -/
def received (c : WFChart D) (s : Snapshot D c.n) (e : Event D.Val) : Mach D c.n :=
  runInstrs c (Mach.bind ⟨s, []⟩ e) (externalInstrs c s e)

/-- External event `e` fires a transition in `s`. -/
def Fires (v : Variant) (c : WFChart D) (s : Snapshot D c.n) (e : Event D.Val) : Prop :=
  ∃ m, Spec.Microstep v c (received c s e) (some e.name) m

def _root_.Harel.Core.Status.isRunning {V : Type} : Status V → Bool
  | .running => true
  | _ => false

/-- Every reachable running snapshot has an environment event that fires a transition. -/
def DeadlockFree (v : Variant) (c : WFChart D) (env : List (Event D.Val)) : Prop :=
  ∀ s, Reachable v c env s → s.status.isRunning = true → ∃ e ∈ env, Fires v c s e

/-- Whenever state `S` is active in a reachable running snapshot, event `e` fires a transition. -/
def NeverDropped (v : Variant) (c : WFChart D) (env : List (Event D.Val)) (e : Event D.Val)
    (S : Fin c.n) : Prop :=
  ∀ s, Reachable v c env s → s.status.isRunning = true → s.config.mem S = true → Fires v c s e

/-- Whether external event `e` fires a transition in `s`, computed. -/
def fires (v : Variant) (c : WFChart D) (s : Snapshot D c.n) (e : Event D.Val) : Bool :=
  (Interp.microstep v c (received c s e) (some e.name)).1

theorem fires_iff (v : Variant) (c : WFChart D) (s : Snapshot D c.n) (e : Event D.Val) :
    fires v c s e = true ↔ Fires v c s e := by
  constructor
  · intro h
    refine ⟨(Interp.microstep v c (received c s e) (some e.name)).2, ?_⟩
    rw [Spec.microstep_iff]
    exact Prod.ext h rfl
  · rintro ⟨m, hm⟩
    rw [Spec.microstep_iff] at hm
    simp [fires, hm]

/-- The state named `id`, for properties written with state ids. -/
def inState (c : WFChart D) (id : String) (s : Snapshot D c.n) : Bool :=
  s.config.toList.any fun i => (c.state i).id == id

/-! ## Snapshot equality -/

section eq
variable [DecidableEq D.Store] [DecidableEq D.Val] {n : Nat}

instance {V : Type} [DecidableEq V] : DecidableEq (Status V) := fun a b =>
  match a, b with
  | .running, .running => isTrue rfl
  | .halted, .halted => isTrue rfl
  | .done x, .done y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse fun h' => by cases h'; exact h rfl
  | .running, .halted | .running, .done _ | .halted, .running | .halted, .done _
  | .done _, .running | .done _, .halted => isFalse (by intro h; cases h)

/-- Field-wise equality of snapshots. -/
def snapEq (a b : Snapshot D n) : Bool :=
  decide (a.config = b.config) && decide (a.history = b.history) &&
  decide (a.entered = b.entered) && decide (a.store = b.store) &&
  decide (a.internal = b.internal) && decide (a.invocations = b.invocations) &&
  decide (a.sendIds = b.sendIds) && decide (a.sendCount = b.sendCount) &&
  decide (a.invokeCount = b.invokeCount) && decide (a.sessionid = b.sessionid) &&
  decide (a.status = b.status) && decide (a.toInvoke = b.toInvoke) && decide (a.peers = b.peers)

theorem snapEq_sound {a b : Snapshot D n} (h : snapEq a b = true) : a = b := by
  cases a; cases b
  simp only [snapEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  subst_vars
  rfl

end eq

/-- The Null datamodel's store and values are `Unit`. -/
instance : DecidableEq Null.Store := inferInstanceAs (DecidableEq Unit)
instance : DecidableEq Null.Val := inferInstanceAs (DecidableEq Unit)

/-! ## Bucketed snapshot sets -/

/-- The bucket of a snapshot: its last active state in document order. -/
def key {n : Nat} (s : Snapshot D n) : Nat := (s.config.toList.getLast?.map Fin.val).getD 0

/-- A set of snapshots in buckets by `key`. -/
structure Inv (D : Datamodel) (n : Nat) where
  buckets : List (List (Snapshot D n))

namespace Inv
variable [DecidableEq D.Store] [DecidableEq D.Val] {n : Nat}

def empty (n : Nat) : Inv D n := ⟨List.replicate n []⟩

/-- Every snapshot of the set. -/
def all (I : Inv D n) : List (Snapshot D n) := I.buckets.flatten

def mem (I : Inv D n) (s : Snapshot D n) : Bool := (I.buckets.getD (key s) []).any (snapEq s)

def insert (I : Inv D n) (s : Snapshot D n) : Inv D n :=
  ⟨I.buckets.modify (key s) (s :: ·)⟩

theorem mem_all {I : Inv D n} {s : Snapshot D n} (h : I.mem s = true) : s ∈ I.all := by
  simp only [mem, List.any_eq_true] at h
  obtain ⟨t, ht, he⟩ := h
  rw [snapEq_sound he]
  simp only [List.getD_eq_getElem?_getD] at ht
  cases hb : I.buckets[key s]? with
  | none => rw [hb] at ht; simp at ht
  | some b =>
    rw [hb] at ht
    exact List.mem_flatten.mpr ⟨b, List.mem_of_getElem? hb, ht⟩

end Inv

/-! ## Exploration -/

section explore
variable [DecidableEq D.Store] [DecidableEq D.Val]
variable (v : Variant) (c : WFChart D) (env : List (Event D.Val)) (fuel : Nat)

/-- Why exploration stopped without a closed set. -/
inductive Stop where
  /-- Stabilisation ran out of fuel after these events. -/
  | diverges (events : List String)
  /-- The state space did not close within the round budget. -/
  | unbounded (rounds snapshots : Nat)
deriving Repr, DecidableEq

/-- One breadth-first round: the macrosteps of the frontier on every environment event, the
new snapshots added to the set and to the next frontier. Snapshots carry the event names that
reached them, newest first. -/
def round : Inv D c.n → List (Snapshot D c.n × List (Event D.Val)) →
    List (Snapshot D c.n × List (Event D.Val)) →
    Except Stop (Inv D c.n × List (Snapshot D c.n × List (Event D.Val)))
  | I, [], next => .ok (I, next)
  | I, (s, tr) :: rest, next =>
    let step := env.foldl (fun acc e => acc.bind fun (I, next) =>
      match Interp.macrostep fuel v c s e with
      | .outOfFuel => .error (.diverges ((e :: tr).reverse.map (·.name)))
      | .ok s' _ => if I.mem s' then .ok (I, next) else .ok (I.insert s', (s', e :: tr) :: next))
      (Except.ok (I, next))
    match step with
    | .ok (I, next) => round I rest next
    | .error e => .error e

/-- Explore for at most `rounds` rounds from `I` and `frontier`. -/
def exploreFrom : Nat → Inv D c.n → List (Snapshot D c.n × List (Event D.Val)) →
    Except Stop (Inv D c.n)
  | _, I, [] => .ok I
  | 0, I, _ => .error (.unbounded 0 I.all.length)
  | k + 1, I, frontier =>
    match round v c env fuel I frontier [] with
    | .ok (I, next) => exploreFrom k I next
    | .error e => .error e

/-- The snapshots reachable on `env`, or why they could not be enumerated. -/
def explore (rounds : Nat) : Except Stop (Inv D c.n) :=
  match Interp.start fuel v c with
  | .outOfFuel => .error (.diverges [])
  | .ok s₀ _ => exploreFrom v c env fuel rounds ((Inv.empty c.n).insert s₀) [(s₀, [])]

end explore

end Harel.Check
