import Harel.Termination.Sound

/-!
# Fuel-free start and macrostep

A certified chart's start and every macrostep, from any snapshot, terminate. `startTotal` and
`macrostepTotal` find the least fuel that suffices, by a search that well-founded recursion on
the existence proof bounds, and return the interpreter's result at that fuel.
-/

namespace Harel.Termination

open Harel.Core

variable {D : Datamodel}

/-! ## Least-number search -/

/-- The least `n ≥ i` with `p n`, given one exists and none below `i` does. -/
def findFrom (p : Nat → Bool) (h : ∃ n, p n = true) (i : Nat) (hi : ∀ j < i, p j = false) :
    { n // p n = true } :=
  if hp : p i = true then ⟨i, hp⟩
  else findFrom p h (i + 1) fun j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hi j hj
    · simpa using hp
termination_by Classical.choose h - i
decreasing_by
  have hw := Classical.choose_spec h
  have : i < Classical.choose h := by
    refine Nat.lt_of_not_le fun hle => ?_
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · rw [hi _ hlt] at hw; cases hw
    · rw [heq] at hw; exact hp hw
  omega

/-- The least `n` with `p n`. -/
def findNat (p : Nat → Bool) (h : ∃ n, p n = true) : { n // p n = true } :=
  findFrom p h 0 fun _ h => absurd h (Nat.not_lt_zero _)

/-! ## Start and macrosteps terminate -/

section
variable {c : WFChart D} {cert : TermCert}

theorem start_terminates (hk : Checked c cert) (v : Variant) :
    ∃ k s effs, Spec.StartN v c k s effs := by
  have h₁ := (Spec.runI_iff c (startInstrs c) ⟨Snapshot.initial c, []⟩ _).mpr rfl
  let m₁ := runInstrs c ⟨Snapshot.initial c, []⟩ (startInstrs c)
  have h₂ := (Spec.runI_iff c (startEntryInstrs v c m₁) m₁ _).mpr rfl
  obtain ⟨k, m', hs⟩ := settle_terminates hk v (startPost c _ _)
  exact ⟨k, m'.snap, m'.effs, .mk h₁ h₂ hs⟩

theorem macrostep_terminates (hk : Checked c cert) (v : Variant) (s : Snapshot D c.n)
    (e : Event D.Val) : ∃ k s' effs, Spec.MacrostepN v c s e k s' effs := by
  by_cases hst : s.status = .running
  · have h₁ := (Spec.runI_iff c (externalInstrs c s e) (Mach.bind ⟨s, []⟩ e) _).mpr rfl
    rcases Spec.microstep_cases v c (runInstrs c (Mach.bind ⟨s, []⟩ e) (externalInstrs c s e))
      (some e.name) with ⟨hμ, -⟩ | ⟨hn, -⟩
    · obtain ⟨k, m', hs⟩ := settle_terminates hk v _
      exact ⟨k + 1, m'.snap, m'.effs, .taken hst h₁ hμ hs⟩
    · obtain ⟨k, m', hs⟩ := settle_terminates hk v _
      exact ⟨k + 1, m'.snap, m'.effs, .ignored hst h₁ hn hs⟩
  · exact ⟨0, s, [], .notRunning hst⟩

end

/-- Whether a run finished within its fuel. -/
def _root_.Harel.Core.Result.isOk {n : Nat} : Result D n → Bool
  | .ok _ _ => true
  | .outOfFuel => false

/-- The snapshot and effects of a finished run. -/
def _root_.Harel.Core.Result.get {n : Nat} : (r : Result D n) → r.isOk = true → Snapshot D n × List (Effect D.Val)
  | .ok s effs, _ => (s, effs)
  | .outOfFuel, h => absurd h (by simp [Result.isOk])

theorem _root_.Harel.Core.Result.get_eq {n : Nat} {r : Result D n} {h : r.isOk = true} : r = .ok (r.get h).1 (r.get h).2 := by
  cases r with
  | ok s effs => rfl
  | outOfFuel => simp [Result.isOk] at h

/-! ## The fuel-free interpreter -/

section
variable {c : WFChart D} {cert : TermCert}

theorem start_isOk (hk : Checked c cert) (v : Variant) :
    ∃ fuel, (Interp.start fuel v c).isOk = true := by
  obtain ⟨k, s, effs, h⟩ := start_terminates hk v
  exact ⟨k, by rw [Interp.start_complete k k v c s effs h (Nat.le_refl _)]; rfl⟩

theorem macrostep_isOk (hk : Checked c cert) (v : Variant) (s : Snapshot D c.n) (e : Event D.Val) :
    ∃ fuel, (Interp.macrostep fuel v c s e).isOk = true := by
  obtain ⟨k, s', effs, h⟩ := macrostep_terminates hk v s e
  exact ⟨k, by rw [Interp.macrostep_complete k k v c s s' e effs h (Nat.le_refl _)]; rfl⟩

end

/-- **Start a certified chart** without fuel. -/
-- @tg: implements:: [[openspec:termination#Total Macrostep For Certified Charts]]
def startTotal (v : Variant) (c : WFChart D) (cert : TermCert) (h : check c cert = true) :
    Snapshot D c.n × List (Effect D.Val) :=
  let n := findNat (fun f => (Interp.start f v c).isOk) (start_isOk (checked h) v)
  (Interp.start n.1 v c).get n.2

/-- **A macrostep of a certified chart** without fuel, from any snapshot. -/
-- @tg: implements:: [[openspec:termination#Total Macrostep For Certified Charts]]
def macrostepTotal (v : Variant) (c : WFChart D) (cert : TermCert) (h : check c cert = true)
    (s : Snapshot D c.n) (e : Event D.Val) : Snapshot D c.n × List (Effect D.Val) :=
  let n := findNat (fun f => (Interp.macrostep f v c s e).isOk) (macrostep_isOk (checked h) v s e)
  (Interp.macrostep n.1 v c s e).get n.2

section
variable {c : WFChart D} {cert : TermCert}

/-- `startTotal` is the interpreter's start with any fuel from some point on. -/
theorem startTotal_eq (v : Variant) (h : check c cert = true) :
    ∃ fuel, ∀ f, fuel ≤ f →
      Interp.start f v c = .ok (startTotal v c cert h).1 (startTotal v c cert h).2 := by
  let n := findNat (fun f => (Interp.start f v c).isOk) (start_isOk (checked h) v)
  have he : Interp.start n.1 v c = .ok (startTotal v c cert h).1 (startTotal v c cert h).2 :=
    Result.get_eq
  obtain ⟨k, hk, hs⟩ := Interp.start_sound n.1 v c _ _ he
  exact ⟨k, fun f hf => Interp.start_complete f k v c _ _ hs hf⟩

/-- `macrostepTotal` is the interpreter's macrostep with any fuel from some point on. -/
theorem macrostepTotal_eq (v : Variant) (h : check c cert = true) (s : Snapshot D c.n)
    (e : Event D.Val) :
    ∃ fuel, ∀ f, fuel ≤ f →
      Interp.macrostep f v c s e =
        .ok (macrostepTotal v c cert h s e).1 (macrostepTotal v c cert h s e).2 := by
  let n := findNat (fun f => (Interp.macrostep f v c s e).isOk) (macrostep_isOk (checked h) v s e)
  have he : Interp.macrostep n.1 v c s e =
      .ok (macrostepTotal v c cert h s e).1 (macrostepTotal v c cert h s e).2 :=
    Result.get_eq
  obtain ⟨k, hk, hm⟩ := Interp.macrostep_sound n.1 v c s _ e _ he
  exact ⟨k, fun f hf => Interp.macrostep_complete f k v c s _ e _ hm hf⟩

/-- **A certificate is sound**: a certified chart's start, and every macrostep from any
snapshot, finish within some fuel, and from then on with any larger fuel. -/
-- @tg: implements:: [[openspec:termination#Termination Certificate]]
theorem certify_sound (hc : certify c = some cert) (v : Variant) :
    (∃ fuel, ∀ f, fuel ≤ f → (Interp.start f v c).isOk = true) ∧
    ∀ s e, ∃ fuel, ∀ f, fuel ≤ f → (Interp.macrostep f v c s e).isOk = true := by
  have h := certify_check hc
  refine ⟨?_, fun s e => ?_⟩
  · obtain ⟨k, hk⟩ := startTotal_eq v h
    exact ⟨k, fun f hf => by rw [hk f hf]; rfl⟩
  · obtain ⟨k, hk⟩ := macrostepTotal_eq v h s e
    exact ⟨k, fun f hf => by rw [hk f hf]; rfl⟩

end

end Harel.Termination
