import Harel.Check.Props

/-!
# Certificates and their verifiers

A certificate carries the microstep fuel every start and macrostep needs, and how many
breadth-first rounds enumerate the reachable snapshots. Its verifier, a Boolean function the
kernel evaluates with `decide +kernel`, rebuilds the bucketed set of snapshots (`explore`),
checks that it contains the start and is closed under every environment event at that fuel
(`covers`), and checks the property on each member. A reachability certificate is the fuel and
an event trace, replayed from the start.

Soundness goes through the interpreter's `start_sound` and `macrostep_sound` and the
specification's determinism, so the fuel need not be related to any termination argument.
-/

namespace Harel.Check

open Harel.Core

variable {D : Datamodel} [DecidableEq D.Store] [DecidableEq D.Val]

/-- An invariant certificate: the fuel for each start and macrostep, and the exploration rounds. -/
-- @tg: implements:: [[openspec:property-checking#Certificates]]
structure Cert where
  fuel : Nat
  rounds : Nat
deriving Repr, DecidableEq

/-- A reachability certificate: the fuel and the environment events that lead to the snapshot. -/
-- @tg: implements:: [[openspec:property-checking#Certificates]]
structure Witness (V : Type) where
  fuel : Nat
  events : List (Event V)

section
variable (v : Variant) (c : WFChart D) (env : List (Event D.Val))

/-- `I` contains the start and is closed under the macrosteps on `env`, within `fuel`. -/
def covers (fuel : Nat) (I : Inv D c.n) : Bool :=
  (match Interp.start fuel v c with
   | .ok s₀ _ => I.mem s₀
   | .outOfFuel => false) &&
  I.all.all fun s => env.all fun e =>
    match Interp.macrostep fuel v c s e with
    | .ok s' _ => I.mem s'
    | .outOfFuel => false

/-- The explored set, when it covers the reachable snapshots, satisfies `k`. -/
def withInv (cert : Cert) (k : Inv D c.n → Bool) : Bool :=
  match explore v c env cert.fuel cert.rounds with
  | .ok I => covers v c env cert.fuel I && k I
  | .error _ => false

/-- Verify `Always p`. -/
def checkAlways (p : Snapshot D c.n → Bool) (cert : Cert) : Bool :=
  withInv v c env cert fun I => I.all.all p

/-- Verify `Unreachable p`. -/
def checkUnreachable (p : Snapshot D c.n → Bool) (cert : Cert) : Bool :=
  checkAlways v c env (fun s => !p s) cert

/-- Verify `DeadlockFree`. -/
def checkDeadlockFree (cert : Cert) : Bool :=
  withInv v c env cert fun I => I.all.all fun s =>
    !s.status.isRunning || env.any (fires v c s)

/-- Verify `NeverDropped e S`. -/
def checkNeverDropped (e : Event D.Val) (S : Fin c.n) (cert : Cert) : Bool :=
  withInv v c env cert fun I => I.all.all fun s =>
    !s.status.isRunning || !s.config.mem S || fires v c s e

/-- Run the macrosteps on `evs` from `s`. -/
def replay (fuel : Nat) (s : Snapshot D c.n) : List (Event D.Val) → Option (Snapshot D c.n)
  | [] => some s
  | e :: evs =>
    match Interp.macrostep fuel v c s e with
    | .ok s' _ => replay fuel s' evs
    | .outOfFuel => none

/-- Verify `Reach p`. -/
def checkWitness (p : Snapshot D c.n → Bool) (w : Witness D.Val) : Bool :=
  w.events.all (fun e => decide (e ∈ env)) &&
  match Interp.start w.fuel v c with
  | .ok s₀ _ =>
    match replay v c w.fuel s₀ w.events with
    | some t => p t
    | none => false
  | .outOfFuel => false

end

/-! ## Soundness -/

section
variable {v : Variant} {c : WFChart D} {env : List (Event D.Val)}

omit [DecidableEq D.Store] [DecidableEq D.Val] in
theorem start_spec {fuel : Nat} {s : Snapshot D c.n} {effs : List (Effect D.Val)}
    (h : Interp.start fuel v c = .ok s effs) : Spec.Start v c s effs := by
  obtain ⟨k, -, hk⟩ := Interp.start_sound fuel v c s effs h
  exact ⟨k, hk⟩

omit [DecidableEq D.Store] [DecidableEq D.Val] in
theorem macrostep_spec {fuel : Nat} {s s' : Snapshot D c.n} {e : Event D.Val}
    {effs : List (Effect D.Val)} (h : Interp.macrostep fuel v c s e = .ok s' effs) :
    Spec.Macrostep v c s e s' effs := by
  obtain ⟨k, -, hk⟩ := Interp.macrostep_sound fuel v c s s' e effs h
  exact ⟨k, hk⟩

/-- A covering set contains every reachable snapshot. -/
theorem covers_sound {fuel : Nat} {I : Inv D c.n} (h : covers v c env fuel I = true) :
    ∀ {s}, Reachable v c env s → s ∈ I.all := by
  simp only [covers, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, hc⟩ := h
  intro s hr
  induction hr with
  | start hst =>
    revert hs
    match hi : Interp.start fuel v c with
    | .ok s₀ effs₀ =>
      intro hs
      obtain ⟨rfl, -⟩ := Spec.start_deterministic v c _ _ _ _ hst (start_spec hi)
      exact Inv.mem_all hs
    | .outOfFuel => intro hs; cases hs
  | step _ he hm ih =>
    have := hc _ ih _ he
    revert this
    match hi : Interp.macrostep fuel v c _ _ with
    | .ok t effs =>
      intro ht
      obtain ⟨rfl, -⟩ := Spec.macrostep_deterministic v c _ _ _ _ _ _ hm (macrostep_spec hi)
      exact Inv.mem_all ht
    | .outOfFuel => intro ht; cases ht

theorem withInv_sound {cert : Cert} {k : Inv D c.n → Bool} (h : withInv v c env cert k = true) :
    ∃ I, k I = true ∧ ∀ s, Reachable v c env s → s ∈ I.all := by
  unfold withInv at h
  split at h
  · rename_i I _
    simp only [Bool.and_eq_true] at h
    exact ⟨I, h.2, fun _ hr => covers_sound h.1 hr⟩
  · cases h

/-- **An accepted invariant certificate proves `Always p`.** -/
-- @tg: implements:: [[openspec:property-checking#Kernel-Checked Certificate Verifiers]]
theorem invariant_sound {p : Snapshot D c.n → Bool} {cert : Cert}
    (h : checkAlways v c env p cert = true) : Always v c env p := by
  obtain ⟨I, hp, hI⟩ := withInv_sound h
  intro s hr
  exact List.all_eq_true.mp hp s (hI s hr)

/-- An accepted unreachability certificate proves `Unreachable p`. -/
theorem unreachable_sound {p : Snapshot D c.n → Bool} {cert : Cert}
    (h : checkUnreachable v c env p cert = true) : Unreachable v c env p := by
  intro s hr
  have := invariant_sound h s hr
  simpa using this

/-- **An accepted deadlock certificate proves `DeadlockFree`.** -/
theorem deadlockFree_sound {cert : Cert} (h : checkDeadlockFree v c env cert = true) :
    DeadlockFree v c env := by
  obtain ⟨I, hp, hI⟩ := withInv_sound h
  intro s hr hrun
  have := List.all_eq_true.mp hp s (hI s hr)
  simp only [hrun, Bool.not_true, Bool.false_or, List.any_eq_true] at this
  obtain ⟨e, he, hf⟩ := this
  exact ⟨e, he, (fires_iff v c s e).mp hf⟩

/-- **An accepted certificate proves `NeverDropped e S`.** -/
theorem neverDropped_sound {e : Event D.Val} {S : Fin c.n} {cert : Cert}
    (h : checkNeverDropped v c env e S cert = true) : NeverDropped v c env e S := by
  obtain ⟨I, hp, hI⟩ := withInv_sound h
  intro s hr hrun hS
  have := List.all_eq_true.mp hp s (hI s hr)
  simp only [hrun, hS, Bool.not_true, Bool.false_or] at this
  exact (fires_iff v c s e).mp this

omit [DecidableEq D.Store] [DecidableEq D.Val] in
theorem replay_reachable {fuel : Nat} : ∀ {s t : Snapshot D c.n} {evs : List (Event D.Val)},
    Reachable v c env s → (∀ e ∈ evs, e ∈ env) → replay v c fuel s evs = some t →
    Reachable v c env t
  | _, _, [], hr, _, h => by cases h; exact hr
  | s, t, e :: evs, hr, he, h => by
    unfold replay at h
    split at h
    · rename_i s' effs hm
      exact replay_reachable (.step hr (he e (List.mem_cons_self ..)) (macrostep_spec hm))
        (fun x hx => he x (List.mem_cons_of_mem _ hx)) h
    · cases h

omit [DecidableEq D.Store] in
/-- **An accepted witness proves `Reach p`.** -/
theorem witness_sound {p : Snapshot D c.n → Bool} {w : Witness D.Val}
    (h : checkWitness v c env p w = true) : Reach v c env p := by
  simp only [checkWitness, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hev, h⟩ := h
  split at h
  · rename_i s₀ effs hs
    split at h
    · rename_i t ht
      exact ⟨t, replay_reachable (.start (start_spec hs)) hev ht, h⟩
    · cases h
  · cases h

end

end Harel.Check
