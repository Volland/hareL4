import Harel.Termination.Cert

/-!
# Certified charts terminate

For a chart with a certificate, every settle — the eventless and internal-event loop after the
initial transition or an external event's microstep — ends, from any machine state. The
measure is the number of queued events at each rank, compared from the highest rank down, with
one more component (whether invocations are pending) just above rank 0:
- processing a handled event of rank `r` removes it and queues only events of lower rank;
- processing an unhandled event (rank 0) removes it and changes nothing else;
- an invocation round, when it queues errors (rank 0), clears the pending invocations.

Lexicographic order on lists of a fixed length is well founded, so `settle_terminates` follows by
well-founded induction.
-/

namespace Harel.Termination

open Harel.Core Harel.Core.Preserves

variable {D : Datamodel}

/-! ## What a check guarantees -/

section facts
variable {c : WFChart D} {cert : TermCert}

theorem handles_false {n : String} (h : handles c n = false) {s : Fin c.n} {tr : Transition D}
    (htr : tr ∈ (c.state s).transitions) : tr.matches (some n) = false := by
  simp only [handles, List.any_eq_false] at h
  have := h s (List.mem_finRange s)
  simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at this
  exact this tr htr

theorem handles_of {n : String} {s : Fin c.n} {tr : Transition D}
    (htr : tr ∈ (c.state s).transitions) (hm : tr.matches (some n) = true) : handles c n = true := by
  cases h : handles c n with
  | true => rfl
  | false => rw [handles_false h htr] at hm; cases hm

theorem allTrans_of {p : Transition D → Bool} (h : allTrans c p = true) {s : Fin c.n}
    {tr : Transition D} (htr : tr ∈ (c.state s).transitions) : p tr = true := by
  simp only [allTrans, List.all_eq_true] at h
  exact h s (List.mem_finRange s) tr htr

/-- The parts of a successful check. -/
structure Checked (c : WFChart D) (cert : TermCert) : Prop where
  eventful : ∀ s (tr : Transition D), tr ∈ (c.state s).transitions → tr.events.isEmpty = false
  error : handles c "error.execution" = false
  comm : handles c "error.communication" = false
  done : ∀ s, handles c ("done.state." ++ (c.state s).id) = false
  blocks : ∀ s, ∀ b ∈ c.blocks s, deadAll c (actsProds b) = true
  bodies : ∀ s (tr : Transition D), tr ∈ (c.state s).transitions → bodyOk c cert tr = true

theorem checked (h : check c cert = true) : Checked c cert := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_finRange,
    true_implies] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨fun s tr htr => by simpa using allTrans_of h1 htr, h2, h3, fun s => by simpa using h4 s,
    h5, fun s tr htr => allTrans_of h6 htr⟩

end facts

/-! ## Ranks -/

section ranks
variable {c : WFChart D} (cert : TermCert)

theorem lookup_mem : ∀ {l : List (String × Nat)} {n : String} {r : Nat},
    l.lookup n = some r → (n, r) ∈ l
  | [], _, _, h => by simp at h
  | (k, v) :: l, n, r, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he
      simp only [Option.some.injEq] at h
      subst h
      simp only [beq_iff_eq] at he
      subst he
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem le_foldl_max : ∀ (l : List (String × Nat)) (init : Nat),
    init ≤ l.foldl (fun m p => max m p.2) init ∧ ∀ p ∈ l, p.2 ≤ l.foldl (fun m p => max m p.2) init
  | [], init => ⟨Nat.le_refl _, by simp⟩
  | p :: l, init => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max init p.2)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 q hq

theorem rank_dead {n : String} (h : handles c n = false) : cert.rank c n = 0 := by
  simp [TermCert.rank, h]

theorem rank_pos {n : String} (h : handles c n = true) : 0 < cert.rank c n := by
  simp only [TermCert.rank, h, ↓reduceIte]
  split <;> simp [TermCert.top]

theorem rank_listed {n : String} {r : Nat} (h : cert.ranks.lookup n = some r) :
    r + 1 < cert.top := by
  have := (le_foldl_max cert.ranks 0).2 _ (lookup_mem h)
  simp only [TermCert.top]
  omega

theorem rank_le_top (n : String) : cert.rank c n ≤ cert.top := by
  simp only [TermCert.rank]
  split
  · split
    · rename_i r hr; exact Nat.le_of_lt (rank_listed cert hr)
    · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem lookup_of_mem : ∀ {l : List (String × Nat)} {q : String × Nat} {p : String},
    q ∈ l → q.1 = p → ∃ r, l.lookup p = some r
  | [], _, _, h, _ => by simp at h
  | (k, v) :: l, q, p, h, hq => by
    simp only [List.lookup]
    split
    · exact ⟨v, rfl⟩
    · rename_i hne
      rcases List.mem_cons.mp h with rfl | h
      · simp only at hq; subst hq; simp at hne
      · exact lookup_of_mem h hq

/-- An event a transition body queues ranks below every event the transition matches. -/
theorem body_rank {tr : Transition D} {s : Fin c.n} (htr : tr ∈ (c.state s).transitions)
    (hb : bodyOk c cert tr = true) {n : String} (hm : tr.matches (some n) = true)
    {ps : List String} (hps : actsProds tr.body = some ps) :
    ∀ p ∈ ps, cert.rank c p < cert.rank c n := by
  intro p hp
  have hn := handles_of htr hm
  simp only [bodyOk, hps, List.all_eq_true] at hb
  have hbp := hb p hp
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.any_eq_true,
    beq_iff_eq] at hbp
  rcases hbp with hd | ⟨⟨q, hq, hqp⟩, hall⟩
  · rw [rank_dead cert hd]; exact rank_pos cert hn
  · cases hl : cert.ranks.lookup n with
    | some r' =>
      have := List.all_eq_true.mp hall _ (lookup_mem hl)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
      rcases this with h | h
      · rw [hm] at h; cases h
      · exact h
    | none =>
      have htop : cert.rank c n = cert.top := by simp [TermCert.rank, hn, hl]
      rw [htop]
      obtain ⟨r, hr⟩ := lookup_of_mem hq hqp
      simp only [TermCert.rank]
      split
      · rw [hr]; exact rank_listed cert hr
      · simp [TermCert.top]

end ranks

/-! ## Lexicographic order on lists of a fixed length -/

/-- `a` is below `b` in lexicographic order, the two having the same length. -/
inductive LexLt : List Nat → List Nat → Prop where
  | head {a b : Nat} {as bs : List Nat} : a < b → as.length = bs.length → LexLt (a :: as) (b :: bs)
  | tail {a : Nat} {as bs : List Nat} : LexLt as bs → LexLt (a :: as) (a :: bs)

theorem LexLt.length {a b : List Nat} (h : LexLt a b) : a.length = b.length := by
  induction h with
  | head _ hl => simp [hl]
  | tail _ ih => simp [ih]

theorem lexLt_acc : ∀ (n : Nat) (l : List Nat), l.length = n → Acc LexLt l
  | 0, l, hl => by
    rw [List.length_eq_zero_iff.mp hl]
    exact ⟨_, fun y hy => by cases hy⟩
  | n + 1, l, hl => by
    match l, hl with
    | b :: bs, hl =>
      have hbs : bs.length = n := by simpa using hl
      have outer : ∀ b, ∀ bs : List Nat, bs.length = n → Acc LexLt (b :: bs) := by
        intro b
        induction b using Nat.strongRecOn with
        | _ b ihb =>
          intro bs hbs
          have hacc := lexLt_acc n bs hbs
          induction hacc with
          | intro bs _ ihbs =>
            refine ⟨_, fun y hy => ?_⟩
            cases hy with
            | head hlt hlen => exact ihb _ hlt _ (by rw [hlen]; assumption)
            | tail hlt => exact ihbs _ hlt (by rw [hlt.length]; assumption)
      exact outer b bs hbs

theorem lexLt_wf : WellFounded LexLt := ⟨fun l => lexLt_acc l.length l rfl⟩

/-- The measure's components from level `j` down: `f j, …, f 1`, then `g`, then `f 0`. -/
def levels (f : Nat → Nat) (g : Nat) : Nat → List Nat
  | 0 => [g, f 0]
  | j + 1 => f (j + 1) :: levels f g j

theorem levels_length (f : Nat → Nat) (g : Nat) : ∀ j, (levels f g j).length = j + 2
  | 0 => rfl
  | j + 1 => by simp [levels, levels_length f g j]

/-- A level `r ≥ 1` decreases and no higher level changes. -/
theorem levels_lt_high {f f' : Nat → Nat} {g g' : Nat} {r : Nat} (hr : 1 ≤ r) (hlt : f' r < f r) :
    ∀ L, r ≤ L → (∀ j, r < j → j ≤ L → f' j = f j) → LexLt (levels f' g' L) (levels f g L)
  | 0, hL, _ => by omega
  | L + 1, hL, heq => by
    by_cases h : r = L + 1
    · subst h
      exact .head hlt (by simp [levels_length])
    · simp only [levels]
      rw [heq (L + 1) (by omega) (Nat.le_refl _)]
      exact .tail (levels_lt_high hr hlt L (by omega) fun j h1 h2 => heq j h1 (by omega))

/-- The pending-invocation component decreases and no level above 0 changes. -/
theorem levels_lt_flag {f f' : Nat → Nat} {g g' : Nat} (hlt : g' < g) :
    ∀ L, (∀ j, 1 ≤ j → j ≤ L → f' j = f j) → LexLt (levels f' g' L) (levels f g L)
  | 0, _ => .head hlt rfl
  | L + 1, heq => by
    simp only [levels]
    rw [heq (L + 1) (by omega) (Nat.le_refl _)]
    exact .tail (levels_lt_flag hlt L fun j h1 h2 => heq j h1 (by omega))

/-- Level 0 decreases and nothing else changes. -/
theorem levels_lt_zero {f f' : Nat → Nat} {g : Nat} (hlt : f' 0 < f 0) :
    ∀ L, (∀ j, 1 ≤ j → j ≤ L → f' j = f j) → LexLt (levels f' g L) (levels f g L)
  | 0, _ => .tail (.head hlt rfl)
  | L + 1, heq => by
    simp only [levels]
    rw [heq (L + 1) (by omega) (Nat.le_refl _)]
    exact .tail (levels_lt_zero hlt L fun j h1 h2 => heq j h1 (by omega))

/-! ## What a microstep queues -/

/-- While processing `ev₀`, the queue is `q₀` with events appended whose names satisfy `A`. -/
def Appended (ev₀ : Option String) (A : String → Prop) (q₀ : List (Event D.Val)) : Invariant D :=
  fun ev _ q _ => ev = ev₀ → ∃ new, q = q₀ ++ new ∧ ∀ x ∈ new, A x.name

section appended
variable {ev₀ : Option String} {A : String → Prop} {q₀ : List (Event D.Val)}

theorem appended_grow {P : String → Prop} {ev : Option String} {st st' : ExState D}
    (hP : ev = ev₀ → ∀ n, P n → A n) (h : Grows P st st')
    (hs : st.Holds (Appended ev₀ A q₀) ev) : st'.Holds (Appended ev₀ A q₀) ev := by
  intro he
  obtain ⟨new, e, hn⟩ := hs he
  obtain ⟨n2, e2, a2⟩ := h
  refine ⟨new ++ n2, by rw [e2, e, List.append_assoc], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact hn x hx
  · exact hP he _ (a2 x hx)

theorem runEM_grow {P : String → Prop} (hE : P "error.execution") {m : EM D Unit} (h : EMG P m)
    (st : ExState D) : Grows P st (runEM m st).1 := by
  have := h st
  unfold runEM
  revert this
  rcases EM.run m st with ⟨r, st'⟩
  cases r with
  | ok a => exact fun h' => h'.1
  | error e => exact fun h' => h'.trans (Grows.raiseError e hE)

end appended

section obligations
variable {c : WFChart D} {cert : TermCert}

/-- The names no transition handles. -/
abbrev Dead (c : WFChart D) (n : String) : Prop := handles c n = false

theorem allowed_nil_dead (hk : Checked c cert) {n : String} (h : Allowed [] n) : Dead c n := by
  rcases h with h | h | h
  · cases h
  · subst h; exact hk.error
  · subst h; exact hk.comm

theorem deadAll_some {o : Option (List String)} (h : deadAll c o = true) :
    ∃ ps, o = some ps ∧ ∀ p ∈ ps, Dead c p := by
  cases o with
  | none => cases h
  | some ps =>
    simp only [deadAll, List.all_eq_true, Bool.not_eq_true'] at h
    exact ⟨ps, rfl, h⟩

/-- **The step obligations of `Appended`**: when every unhandled name satisfies `A`, and so
does every name the body of a transition matching `ev₀` queues, every instruction a microstep on
`ev₀` runs only appends events satisfying `A`. -/
theorem appended_obligations (hk : Checked c cert) (ev₀ : Option String) (A : String → Prop)
    (hdead : ∀ n, Dead c n → A n)
    (hbody : ∀ s (tr : Transition D), tr ∈ (c.state s).transitions → tr.matches ev₀ = true →
      ∀ ps, actsProds tr.body = some ps → ∀ p ∈ ps, A p)
    (q₀ : List (Event D.Val)) : StepObligations c (Appended ev₀ A q₀) (fun _ => True) where
  forward := fun _ _ _ _ _ _ h _ => h
  uninvoke := fun _ _ _ _ _ h => h
  raiseDone := fun _ _ _ _ a h he => by
    obtain ⟨new, e, hn⟩ := h he
    refine ⟨new ++ [{ name := "done.state." ++ (c.state a).id, type := .platform }],
      by rw [e, List.append_assoc], fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact hn x hx
    · simp only [List.mem_singleton] at hx
      subst hx
      exact hdead _ (hk.done a)
  block := fun _ ctx s b st hb h => by
    obtain ⟨ps, hps, hd⟩ := deadAll_some (hk.blocks s b hb)
    refine appended_grow (fun _ n hn => hdead n ?_) (execBlock_grows ctx hps st) h
    rcases hn with hn | hn
    · exact hd n hn
    · exact allowed_nil_dead hk (Or.inr hn)
  body := fun ev ctx s tr st htr hm h => by
    have hb := hk.bodies s tr htr
    cases hps : actsProds tr.body with
    | none => simp [bodyOk, hps] at hb
    | some ps =>
      refine appended_grow (fun he n hn => ?_) (execBlock_grows ctx hps st) h
      subst he
      rcases hn with hn | hn
      · exact hbody s tr htr hm ps hps n hn
      · exact hdead n (allowed_nil_dead hk (Or.inr hn))
  cond := fun ev ctx s tr g st _ _ _ h => by
    split
    · exact appended_grow (P := Dead c) (fun _ => hdead) (Grows.raiseError _ hk.error)
        (st := { st with store := _ }) (fun he => h he)
    · exact fun he => h he
  declare := fun ev ctx s d st _ h => by
    unfold runDeclare
    split
    · exact appended_grow (P := Dead c) (fun _ => hdead)
        (runEM_grow hk.error (EMQ.dm' _) st) h
    · have hg := (evalData_g ctx (P := Dead c) d).grows st
      split
      · rename_i v st' hr
        rw [hr] at hg
        exact appended_grow (P := Dead c) (fun _ => hdead)
          (hg.trans (runEM_grow hk.error (EMQ.dm' _) st')) h
      · rename_i e st' hr
        rw [hr] at hg
        exact appended_grow (P := Dead c) (fun _ => hdead) (hg.trans (Grows.raiseError e hk.error)) h
  done := fun ev ctx s p st _ h => by
    have hg := (evalDone_g ctx (P := Dead c) (c.state s).donedata).grows st
    unfold runDone
    dsimp only
    split
    · rename_i v st' hr
      rw [hr] at hg
      exact appended_grow (P := Dead c) (fun _ => hdead)
        (hg.trans (Grows.enqueue (hk.done p))) h
    · rename_i e st' hr
      rw [hr] at hg
      exact appended_grow (P := Dead c) (fun _ => hdead)
        ((hg.trans (Grows.raiseError e hk.error)).trans (Grows.enqueue (hk.done p))) h
  invoke := fun ev ctx s k inv st _ h => by
    have hg := (evalInvoke_g ctx (P := Dead c) inv (c.state s).id).grows st
    split
    · rename_i id type src data content st' hr
      rw [hr] at hg
      exact appended_grow (P := Dead c) (fun _ => hdead) (hg.trans (Grows.same rfl)) h
    · rename_i e st' hr
      rw [hr] at hg
      exact appended_grow (P := Dead c) (fun _ => hdead) (hg.trans (Grows.raiseError e hk.error)) h

end obligations

/-! ## Frozen steps -/

section frozen
variable {c : WFChart D} {cert : TermCert}

/-- With no transition matching `ev`, no microstep happens on it. -/
theorem no_microstep {ev : Option String}
    (hno : ∀ s (tr : Transition D), tr ∈ (c.state s).transitions → tr.matches ev = false)
    {v : Variant} {m m' : Mach D c.n} : ¬ Spec.Microstep v c m ev m' := by
  rintro ⟨cands, S, m₁, hs, ⟨t, ht⟩, -⟩
  obtain ⟨tr, -, hmem, hmt⟩ := select_matches v m ev cands S m₁ hs t ht
  rw [hno _ tr hmem] at hmt
  cases hmt

/-- With no transition matching `ev`, selection leaves the queue as it was. -/
theorem frozen_internal {ev : Option String}
    (hno : ∀ s (tr : Transition D), tr ∈ (c.state s).transitions → tr.matches ev = false)
    {v : Variant} {m m' : Mach D c.n} (h : Spec.NoMicrostep v c m ev m') :
    m'.snap.internal = m.snap.internal := by
  have hc : CondKeeps c (fun ev' _ q _ => ev' = ev → q = m.snap.internal) := by
    intro ev' _ s tr _ _ htr hm _ _
    by_cases hev : ev' = ev
    · subst hev
      rw [hno s tr htr] at hm
      cases hm
    · split <;> exact fun h => absurd h hev
  exact noMicrostep_holds hc v m m' ev h (fun _ => rfl) rfl

theorem noMicrostep_snap {ev : Option String} {v : Variant} {m m' : Mach D c.n}
    (h : Spec.NoMicrostep v c m ev m') :
    m'.snap.toInvoke = m.snap.toInvoke ∧ m'.snap.config = m.snap.config := by
  obtain ⟨_, _, ⟨_, -, rfl, -⟩, -⟩ := h
  exact ⟨rfl, rfl⟩

theorem eventless_none (hk : Checked c cert) :
    ∀ s (tr : Transition D), tr ∈ (c.state s).transitions → tr.matches none = false :=
  fun s tr htr => hk.eventful s tr htr

end frozen

/-! ## The measure -/

section measure
variable (cert : TermCert) (c : WFChart D)

/-- How many queued events have rank `j`. -/
def cnt (l : List (Event D.Val)) (j : Nat) : Nat := l.countP fun x => cert.rank c x.name == j

/-- 1 while invocations are pending. -/
def flag (m : Mach D c.n) : Nat := if invokeInstrs c m.snap = [] then 0 else 1

/-- The measure: queue counts from the top rank down, the pending-invocation flag, then the
dead events. -/
def μ (m : Mach D c.n) : List Nat := levels (cnt cert c m.snap.internal) (flag c m) cert.top

variable {cert c}

theorem cnt_cons (e : Event D.Val) (q : List (Event D.Val)) (j : Nat) :
    cnt cert c (e :: q) j = cnt cert c q j + if cert.rank c e.name = j then 1 else 0 := by
  simp only [cnt, List.countP_cons, beq_iff_eq]

theorem cnt_append (q n : List (Event D.Val)) (j : Nat) :
    cnt cert c (q ++ n) j = cnt cert c q j + cnt cert c n j := by
  simp only [cnt, List.countP_append]

theorem cnt_zero {n : List (Event D.Val)} {j : Nat} (h : ∀ x ∈ n, cert.rank c x.name ≠ j) :
    cnt cert c n j = 0 := by
  simp only [cnt, List.countP_eq_zero, beq_iff_eq]
  exact h

theorem flag_congr {m m' : Mach D c.n} (h1 : m'.snap.toInvoke = m.snap.toInvoke)
    (h2 : m'.snap.config = m.snap.config) : flag c m' = flag c m := by
  unfold flag invokeInstrs
  rw [h1, h2]

theorem flag_clear (m : Mach D c.n) : flag c m.clearInvoke = 0 := by
  have : (SSet.empty c.n).toList = [] := by
    simp [SSet.toList, List.filter_eq_nil_iff]
  simp [flag, invokeInstrs, Mach.clearInvoke, this]

end measure

/-! ## Stabilisation terminates -/

section settle
variable {c : WFChart D} {cert : TermCert}

/-- Processing a handled internal event `e` replaces it with events of lower rank. -/
theorem handled_lt (hk : Checked c cert) {v : Variant} {m₁ m₂ : Mach D c.n} {e : Event D.Val}
    {q : List (Event D.Val)} (hq : m₁.snap.internal = e :: q) (hh : handles c e.name = true)
    (hstep : Spec.Microstep v c (m₁.pop.bind e) (some e.name) m₂ ∨
      Spec.NoMicrostep v c (m₁.pop.bind e) (some e.name) m₂) :
    LexLt (μ cert c m₂) (μ cert c m₁) := by
  have hp := appended_obligations hk (some e.name) (fun n => cert.rank c n < cert.rank c e.name)
    (fun n hd => by rw [rank_dead cert hd]; exact rank_pos cert hh)
    (fun s tr htr hm ps hps p hp => body_rank cert htr (hk.bodies s tr htr) hm hps p hp) q
  let A : String → Prop := fun n => cert.rank c n < cert.rank c e.name
  have h0 : (m₁.pop.bind e).ex.Holds (Appended (some e.name) A q) (some e.name) := fun _ =>
    ⟨[], by show m₁.snap.internal.tail = q ++ []; rw [hq]; simp, by simp⟩
  have h2 : m₂.ex.Holds (Appended (some e.name) A q) (some e.name) := by
    rcases hstep with hμ | hn
    · exact microstep_holds hp v _ _ _ hμ h0
    · exact noMicrostep_holds hp.cond v _ _ _ hn h0
  obtain ⟨new, hnew, hlow⟩ := h2 rfl
  have hint : m₂.snap.internal = q ++ new := hnew
  have hr := rank_pos cert hh
  refine levels_lt_high (r := cert.rank c e.name) hr ?_ _ (rank_le_top cert _) ?_
  · rw [hint, hq, cnt_append, cnt_cons, cnt_zero (n := new) (fun x hx => Nat.ne_of_lt (hlow x hx))]
    simp
  · intro j hj _
    rw [hint, hq, cnt_append, cnt_cons, cnt_zero (n := new) (fun x hx => by have := hlow x hx; omega)]
    simp only [Nat.add_zero, Nat.left_eq_add, ite_eq_right_iff]
    omega

/-- Processing an unhandled internal event pops it and changes nothing else that counts. -/
theorem dead_lt {v : Variant} {m₁ m₂ : Mach D c.n} {e : Event D.Val}
    {q : List (Event D.Val)} (hq : m₁.snap.internal = e :: q) (hd : handles c e.name = false)
    (hn : Spec.NoMicrostep v c (m₁.pop.bind e) (some e.name) m₂) :
    LexLt (μ cert c m₂) (μ cert c m₁) := by
  have hint : m₂.snap.internal = q := by
    rw [frozen_internal (fun s tr htr => handles_false hd htr) hn]
    show m₁.snap.internal.tail = q
    rw [hq]; rfl
  obtain ⟨h1, h2⟩ := noMicrostep_snap hn
  have hf : flag c m₂ = flag c m₁ := flag_congr h1 h2
  unfold μ
  rw [hf]
  refine levels_lt_zero ?_ _ ?_
  · rw [hint, hq, cnt_cons, rank_dead cert hd]; simp
  · intro j hj _
    rw [hint, hq, cnt_cons, rank_dead cert hd]
    split <;> omega

/-- Starting pending invocations clears the flag and queues only unhandled events. -/
theorem invoke_lt (hk : Checked c cert) {m₁ : Mach D c.n} (hq : m₁.snap.internal = [])
    (hne : (runInstrs c m₁ (invokeInstrs c m₁.snap)).snap.internal ≠ []) :
    LexLt (μ cert c (runInstrs c m₁ (invokeInstrs c m₁.snap)).clearInvoke) (μ cert c m₁) := by
  have hp := appended_obligations hk none (Dead c) (fun _ h => h)
    (fun s tr htr hm => by rw [eventless_none hk s tr htr] at hm; cases hm) []
  have h0 : m₁.ex.Holds (Appended none (Dead c) []) none := fun _ =>
    ⟨[], by show m₁.snap.internal = [] ++ []; rw [hq]; rfl, by simp⟩
  obtain ⟨new, hnew, hdead⟩ := runI_holds hp none ((Spec.runI_iff _ _ _ _).mpr rfl)
    (invokeInstrs_ok _ none) h0 rfl
  have hint : (runInstrs c m₁ (invokeInstrs c m₁.snap)).clearInvoke.snap.internal = new := by
    show (runInstrs c m₁ (invokeInstrs c m₁.snap)).snap.internal = new
    exact hnew
  have hf : flag c m₁ = 1 := by
    unfold flag
    split
    · rename_i h
      rw [h] at hne
      exact absurd hq hne
    · rfl
  unfold μ
  rw [hf, flag_clear]
  refine levels_lt_flag (by decide) _ ?_
  intro j hj _
  rw [hint, hq, cnt_zero (fun x hx => by rw [rank_dead cert (hdead x hx)]; omega)]
  rfl

theorem μ_congr {m m₁ : Mach D c.n} (h1 : m₁.snap.internal = m.snap.internal)
    (h2 : flag c m₁ = flag c m) : μ cert c m₁ = μ cert c m := by
  unfold μ
  rw [h1, h2]

/-- **Stabilisation terminates** on a checked chart, from any machine state. -/
theorem settle_terminates (hk : Checked c cert) (v : Variant) :
    ∀ m : Mach D c.n, ∃ k m', Spec.Settle v c m k m' := by
  intro m
  refine (InvImage.wf (μ cert c) lexLt_wf).induction
    (C := fun m => ∃ k m', Spec.Settle v c m k m') m ?_
  intro m ih
  match hs : m.snap.status with
  | .halted => exact ⟨0, _, .halt hs ((Spec.runI_iff _ _ _ _).mpr rfl)⟩
  | .done _ => exact ⟨0, m, .isDone hs⟩
  | .running =>
    rcases Spec.microstep_cases v c m none with ⟨hμ, -⟩ | ⟨hn, -⟩
    · exact absurd hμ (no_microstep (eventless_none hk))
    generalize (Interp.microstep v c m none).2 = m₁ at hn
    have hm₁ : μ cert c m₁ = μ cert c m := by
      obtain ⟨h1, h2⟩ := noMicrostep_snap hn
      exact μ_congr (frozen_internal (eventless_none hk) hn) (flag_congr h1 h2)
    match hq : m₁.snap.internal with
    | e :: q =>
      rcases Spec.microstep_cases v c (m₁.pop.bind e) (some e.name) with ⟨hμ, -⟩ | ⟨hn2, -⟩
      · generalize (Interp.microstep v c (m₁.pop.bind e) (some e.name)).2 = m₂ at hμ
        cases hh : handles c e.name with
        | false => exact absurd hμ (no_microstep (fun s tr htr => handles_false hh htr))
        | true =>
          have hlt := handled_lt hk hq hh (Or.inl hμ)
          rw [hm₁] at hlt
          obtain ⟨k, m', h⟩ := ih _ hlt
          exact ⟨k + 1, m', .internal hs hn hq hμ h⟩
      · generalize (Interp.microstep v c (m₁.pop.bind e) (some e.name)).2 = m₂ at hn2
        have hlt : LexLt (μ cert c m₂) (μ cert c m₁) := by
          cases hh : handles c e.name with
          | false => exact dead_lt hq hh hn2
          | true => exact handled_lt hk hq hh (Or.inr hn2)
        rw [hm₁] at hlt
        obtain ⟨k, m', h⟩ := ih _ hlt
        exact ⟨k + 1, m', .internalIgnored hs hn hq hn2 h⟩
    | [] =>
      have hr := (Spec.runI_iff c (invokeInstrs c m₁.snap) m₁ _).mpr rfl
      by_cases he : (runInstrs c m₁ (invokeInstrs c m₁.snap)).snap.internal = []
      · exact ⟨0, _, .stable hs hn hq hr he⟩
      · have hlt := invoke_lt hk hq he
        rw [hm₁] at hlt
        obtain ⟨k, m', h⟩ := ih _ hlt
        exact ⟨k + 1, m', .invokeMore hs hn hq hr he h⟩

end settle

end Harel.Termination
