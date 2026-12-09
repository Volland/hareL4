import Harel.Core.Exec

/-!
# Transition selection

Selection has two parts, as the specification factors them.

* Guard evaluation (W3C 3.13 and Appendix D `selectTransitions`): for each active atomic state
  in document order, its own and then its ancestors' transitions are tried in document order,
  and the first whose event matches and whose condition holds is a candidate. Conditions thread
  the store; an erroring condition counts as false and queues `error.execution` (5.9.1). It is
  defined as the function `gather` and the relation `Spec.Gather`, proven equal.
* The optimal set: among the candidates, the unique set that is pairwise conflict-free and in
  which every omitted candidate is preempted by a member of higher priority (`Spec.Optimal`, a
  declarative DAG kernel). The interpreter computes it greedily in priority order (`greedy`),
  proven optimal and, by uniqueness of kernels, equal to every optimal set.
-/

namespace Harel.Core

variable {D : Datamodel}

/-- A transition, named by its source state and its position among that state's transitions. -/
structure TId (n : Nat) where
  src : Fin n
  pos : Nat
deriving DecidableEq, Repr

/-- W3C event descriptor matching: `*` matches every event; a descriptor matches an event name
equal to it or extending it by `.`-separated tokens; a trailing `.*` or `.` is ignored. -/
def descMatches (desc ev : String) : Bool :=
  if desc == "*" then true
  else
    let d := if desc.endsWith ".*" then (desc.dropEnd 2).toString
      else if desc.endsWith "." then (desc.dropEnd 1).toString else desc
    ev == d || ev.startsWith (d ++ ".")

/-- A transition matches an event (`some name`) or, for eventless selection, `none`. -/
def Transition.matches (t : Transition D) : Option String → Bool
  | none => t.events.isEmpty
  | some e => t.events.any (descMatches · e)

namespace WFChart

variable (c : WFChart D)

def transAt (t : TId c.n) : Option (Transition D) := (c.state t.src).transitions[t.pos]?

/-- Atomic states have no child states. -/
def isAtomic (i : Fin c.n) : Bool := c.size i == 1

def isHistory (i : Fin c.n) : Bool := (c.kind i).isHistory

/-- Proper ancestors, nearest first. -/
def properAncestors (i : Fin c.n) : List (Fin c.n) :=
  ((List.finRange c.n).filter (c.isDescendant · i)).reverse

/-- The transitions tried for an atomic state: its own, then its ancestors', each state's in
document order. -/
def chain (i : Fin c.n) : List (TId c.n × Transition D) :=
  (i :: c.properAncestors i).flatMap fun s =>
    (c.state s).transitions.zipIdx.map fun p => (⟨s, p.2⟩, p.1)

def resolve (ids : List String) : List (Fin c.n) := ids.filterMap c.find

/-- The default targets of a history state. -/
def historyDefault (h : Fin c.n) : List (Fin c.n) :=
  ((c.state h).transitions.head?.map (fun t => c.resolve t.targets)).getD []

/-- Effective targets: a history target stands for its stored value, or its default. -/
def effectiveTargets (hist : Vector (SSet c.n) c.n) (ts : List (Fin c.n)) : List (Fin c.n) :=
  ts.flatMap fun i =>
    if c.isHistory i then
      if (hist[i]).toList.isEmpty then c.historyDefault i else (hist[i]).toList
    else [i]

/-- The transition domain (Appendix D `getTransitionDomain`): `none` for a targetless
transition; the source for an internal transition of a compound state whose effective targets
all lie below it; otherwise the least common compound ancestor. -/
def domain (hist : Vector (SSet c.n) c.n) (t : TId c.n) : Option (Fin c.n) :=
  match c.transAt t with
  | none => none
  | some tr =>
    if tr.targets.isEmpty then none
    else
      let ts := c.effectiveTargets hist (c.resolve tr.targets)
      if tr.internal && c.kind t.src == .state && !c.isAtomic t.src &&
          ts.all (c.isDescendant t.src) then some t.src
      else some (c.lcca t.src ts)

/-- The exit set of one transition in a configuration: the active proper descendants of its
domain. -/
def exitSet (cfg : SSet c.n) (hist : Vector (SSet c.n) c.n) (t : TId c.n) : SSet c.n :=
  SSet.ofPred fun s => cfg.mem s && match c.domain hist t with
    | some d => c.isDescendant d s
    | none => false

/-- Two transitions conflict when their exit sets intersect (W3C 3.13). -/
def conflict (cfg : SSet c.n) (hist : Vector (SSet c.n) c.n) (t u : TId c.n) : Bool :=
  (List.finRange c.n).any fun s => (c.exitSet cfg hist t).mem s && (c.exitSet cfg hist u).mem s

/-- Every transition, in document order. -/
def allTIds : List (TId c.n) :=
  (List.finRange c.n).flatMap fun s =>
    (List.range (c.state s).transitions.length).map fun k => ⟨s, k⟩

end WFChart

/-! ## Priority -/

/-- The priority of a policy: `before t u` when `t` takes precedence over `u`. For
`sourcePostorder` the key is the source's post-order position (descendants before ancestors,
otherwise document order: subtree end, then deeper first), then the transition's position. -/
def Policy.before (p : Policy) (c : WFChart D) (t u : TId c.n) : Bool :=
  match p with
  | .sourcePostorder =>
    let et := t.src.1 + c.size t.src
    let eu := u.src.1 + c.size u.src
    et < eu || (et == eu && (u.src.1 < t.src.1 || (t.src.1 == u.src.1 && t.pos < u.pos)))

/-- A priority is a strict total order. -/
structure PriorityLaws {n : Nat} (before : TId n → TId n → Bool) : Prop where
  irrefl : ∀ t, before t t = false
  trans : ∀ t u w, before t u = true → before u w = true → before t w = true
  total : ∀ t u, t ≠ u → before t u = true ∨ before u t = true

/-- A variant is lawful when its policy is a strict total order on every chart's transitions. -/
def Variant.Lawful (v : Variant) : Prop :=
  ∀ (D : Datamodel) (c : WFChart D), PriorityLaws (v.policy.before c)

theorem Policy.laws (p : Policy) (c : WFChart D) : PriorityLaws (p.before c) := by
  cases p
  refine ⟨fun t => ?_, fun t u w h1 h2 => ?_, fun t u h => ?_⟩
  · simp [Policy.before]
  · simp only [Policy.before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h1 h2 ⊢
    omega
  · simp only [Policy.before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    have : ¬ (t.src.1 = u.src.1 ∧ t.pos = u.pos) := by
      intro ⟨h1, h2⟩; apply h; cases t; cases u; simp_all [Fin.ext_iff]
    omega

/-- `Variant.prose` is lawful. -/
-- @tg: implements:: [[openspec:step-semantics#Shipped Variants Lawful]]
theorem Variant.prose_lawful : Variant.prose.Lawful := fun _ c => Policy.laws _ c

/-- `Variant.appendixD` is lawful. -/
theorem Variant.appendixD_lawful : Variant.appendixD.Lawful := fun _ c => Policy.laws _ c

/-! ## Guard evaluation -/

/-- Try transitions in order; the first that matches the event and whose condition holds. A
condition that errors is false and queues `error.execution`. -/
-- @tg: implements:: [[openspec:datamodel#Errors Become Events]]
def firstEnabled {n : Nat} (ctx : Ctx) (ev : Option String) :
    List (TId n × Transition D) → ExState D → Option (TId n) × ExState D
  | [], st => (none, st)
  | (tid, t) :: rest, st =>
    if t.matches ev then
      match t.cond with
      | none => (some tid, st)
      | some g =>
        match D.evalCond st.store ctx g with
        | (.error e, s') => firstEnabled ctx ev rest ({ st with store := s' }.raiseError e)
        | (.ok true, s') => (some tid, { st with store := s' })
        | (.ok false, s') => firstEnabled ctx ev rest { st with store := s' }
    else firstEnabled ctx ev rest st

/-- Add to an ordered set. -/
def addNew {α : Type} [DecidableEq α] (acc : List α) (x : α) : List α :=
  if x ∈ acc then acc else acc ++ [x]

/-- Guard evaluation over the active atomic states, in document order. -/
def gather (c : WFChart D) (ctx : Ctx) (ev : Option String) :
    List (Fin c.n) → List (TId c.n) → ExState D → List (TId c.n) × ExState D
  | [], acc, st => (acc, st)
  | a :: as, acc, st =>
    match firstEnabled ctx ev (c.chain a) st with
    | (some t, st') => gather c ctx ev as (addNew acc t) st'
    | (none, st') => gather c ctx ev as acc st'

/-- The active atomic states in document order. -/
def WFChart.atomics (c : WFChart D) (cfg : SSet c.n) : List (Fin c.n) :=
  (List.finRange c.n).filter fun i => cfg.mem i && c.isAtomic i

/-- The candidate transitions and the state after evaluating their guards. -/
def candidates (c : WFChart D) (cfg : SSet c.n) (ev : Option String) (st : ExState D) :
    List (TId c.n) × ExState D :=
  gather c (ctxOf c cfg) ev (c.atomics cfg) [] st

namespace Spec

/-- Guard evaluation along one chain, relationally. -/
inductive FirstEnabled {n : Nat} (ctx : Ctx) (ev : Option String) :
    List (TId n × Transition D) → ExState D → Option (TId n) × ExState D → Prop where
  | nil {st} : FirstEnabled ctx ev [] st (none, st)
  | skip {tid t rest st r} : t.matches ev = false → FirstEnabled ctx ev rest st r →
      FirstEnabled ctx ev ((tid, t) :: rest) st r
  | noCond {tid t rest st} : t.matches ev = true → t.cond = none →
      FirstEnabled ctx ev ((tid, t) :: rest) st (some tid, st)
  | condError {tid t rest st g e s' r} : t.matches ev = true → t.cond = some g →
      D.evalCond st.store ctx g = (.error e, s') →
      FirstEnabled ctx ev rest ({ st with store := s' }.raiseError e) r →
      FirstEnabled ctx ev ((tid, t) :: rest) st r
  | condTrue {tid t rest st g s'} : t.matches ev = true → t.cond = some g →
      D.evalCond st.store ctx g = (.ok true, s') →
      FirstEnabled ctx ev ((tid, t) :: rest) st (some tid, { st with store := s' })
  | condFalse {tid t rest st g s' r} : t.matches ev = true → t.cond = some g →
      D.evalCond st.store ctx g = (.ok false, s') →
      FirstEnabled ctx ev rest { st with store := s' } r →
      FirstEnabled ctx ev ((tid, t) :: rest) st r

/-- Guard evaluation over the active atomic states, relationally. -/
inductive Gather (c : WFChart D) (ctx : Ctx) (ev : Option String) :
    List (Fin c.n) → List (TId c.n) → ExState D → List (TId c.n) × ExState D → Prop where
  | nil {acc st} : Gather c ctx ev [] acc st (acc, st)
  | found {a as acc st t st' r} : FirstEnabled ctx ev (c.chain a) st (some t, st') →
      Gather c ctx ev as (addNew acc t) st' r → Gather c ctx ev (a :: as) acc st r
  | none {a as acc st st' r} : FirstEnabled ctx ev (c.chain a) st (none, st') →
      Gather c ctx ev as acc st' r → Gather c ctx ev (a :: as) acc st r

theorem firstEnabled_iff {n : Nat} (ctx : Ctx) (ev : Option String) :
    ∀ (l : List (TId n × Transition D)) (st : ExState D) (r : Option (TId n) × ExState D),
      FirstEnabled ctx ev l st r ↔ firstEnabled ctx ev l st = r
  | [], st, r => by
    constructor
    · intro h; cases h; rfl
    · intro h; rw [firstEnabled] at h; subst h; exact .nil
  | (tid, t) :: rest, st, r => by
    constructor
    · intro h
      cases h with
      | skip hm h =>
        simp only [firstEnabled, hm, Bool.false_eq_true, ↓reduceIte]
        exact (firstEnabled_iff ctx ev rest st r).mp h
      | noCond hm hc => simp only [firstEnabled, hm, hc, ↓reduceIte]
      | condError hm hc he h =>
        simp only [firstEnabled, hm, hc, he, ↓reduceIte]
        exact (firstEnabled_iff ctx ev rest _ r).mp h
      | condTrue hm hc he => simp only [firstEnabled, hm, hc, he, ↓reduceIte]
      | condFalse hm hc he h =>
        simp only [firstEnabled, hm, hc, he, ↓reduceIte]
        exact (firstEnabled_iff ctx ev rest _ r).mp h
    · intro h
      by_cases hm : t.matches ev = true
      · match hc : t.cond with
        | none => simp only [firstEnabled, hm, hc, ↓reduceIte] at h; subst h; exact .noCond hm hc
        | some g =>
          match he : D.evalCond st.store ctx g with
          | (.error e, s') =>
            simp only [firstEnabled, hm, hc, he, ↓reduceIte] at h
            exact .condError hm hc he ((firstEnabled_iff ctx ev rest _ r).mpr h)
          | (.ok true, s') =>
            simp only [firstEnabled, hm, hc, he, ↓reduceIte] at h; subst h; exact .condTrue hm hc he
          | (.ok false, s') =>
            simp only [firstEnabled, hm, hc, he, ↓reduceIte] at h
            exact .condFalse hm hc he ((firstEnabled_iff ctx ev rest _ r).mpr h)
      · have hm' : t.matches ev = false := by simpa using hm
        simp only [firstEnabled, hm', Bool.false_eq_true, ↓reduceIte] at h
        exact .skip hm' ((firstEnabled_iff ctx ev rest st r).mpr h)

theorem gather_iff (c : WFChart D) (ctx : Ctx) (ev : Option String) :
    ∀ (as : List (Fin c.n)) (acc : List (TId c.n)) (st : ExState D) (r : List (TId c.n) × ExState D),
      Gather c ctx ev as acc st r ↔ gather c ctx ev as acc st = r
  | [], acc, st, r => by
    constructor
    · intro h; cases h; rfl
    · intro h; rw [gather] at h; subst h; exact .nil
  | a :: as, acc, st, r => by
    constructor
    · intro h
      cases h with
      | found hf h =>
        rw [gather, (firstEnabled_iff ctx ev _ _ _).mp hf]
        exact (gather_iff c ctx ev as _ _ r).mp h
      | none hf h =>
        rw [gather, (firstEnabled_iff ctx ev _ _ _).mp hf]
        exact (gather_iff c ctx ev as _ _ r).mp h
    · intro h
      rw [gather] at h
      match hf : firstEnabled ctx ev (c.chain a) st with
      | (some t, st') =>
        rw [hf] at h
        exact .found ((firstEnabled_iff ctx ev _ _ _).mpr hf) ((gather_iff c ctx ev as _ _ r).mpr h)
      | (none, st') =>
        rw [hf] at h
        exact .none ((firstEnabled_iff ctx ev _ _ _).mpr hf) ((gather_iff c ctx ev as _ _ r).mpr h)

/-- The optimal transition set among candidates, declaratively (W3C 3.13): every member is a
candidate, members are pairwise conflict-free, and every omitted candidate conflicts with a
member of higher priority. -/
-- @tg: implements:: [[openspec:step-semantics#Relational Specification]] {confidence: partial}
def Optimal (v : Variant) (c : WFChart D) (cfg : SSet c.n) (hist : Vector (SSet c.n) c.n)
    (cands : List (TId c.n)) (S : TId c.n → Bool) : Prop :=
  (∀ t, S t = true → t ∈ cands) ∧
  (∀ t u, S t = true → S u = true → t ≠ u → c.conflict cfg hist t u = false) ∧
  (∀ t ∈ cands, S t = false →
    ∃ u, S u = true ∧ c.conflict cfg hist t u = true ∧ v.policy.before c u t = true)

end Spec

end Harel.Core
