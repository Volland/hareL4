import Harel.Core

/-!
# Internal events executable content can produce

`actsProds b` over-approximates the names of the events a block puts on the internal queue: those
it raises and those it sends to `#_internal`, besides `error.execution` and `error.communication`,
which any block may queue. It is `none` when a name cannot be known statically (an `eventexpr`
sent to a target that may be `#_internal`). `execBlock_grows` proves the approximation sound for
every datamodel: a block only appends to the queue, and only events with those names.
-/

namespace Harel.Termination

open Harel.Core

variable {D : Datamodel}

/-- The name of the event a `<send>` names: `""` without an `event` attribute, unknown for an
expression. -/
def eventNames : Option (LitOrExpr D) → Option (List String)
  | none => some [""]
  | some (.lit n) => some [n]
  | some (.expr _) => none

/-- The internal events a `<send>` can queue: only one whose target is `#_internal` or computed. -/
def sendProds (s : Send D) : Option (List String) :=
  match s.target with
  | none => some []
  | some (.lit t) => if t == "#_internal" then eventNames s.event else some []
  | some (.expr _) => eventNames s.event

mutual
/-- The internal events an action can queue (besides errors). -/
def actProds : Action D → Option (List String)
  | .raise n => some [n]
  | .send s => sendProds s
  | .cond cl => clausesProds cl
  | .foreach _ _ _ body => actsProds body
  | .log .. | .assign .. | .script _ | .cancel _ | .foreign _ => some []
/-- The internal events a block can queue (besides errors). -/
def actsProds : List (Action D) → Option (List String)
  | [] => some []
  | a :: as => (actProds a).bind fun x => (actsProds as).map (x ++ ·)
/-- The internal events the clauses of an `<if>` can queue (besides errors). -/
def clausesProds : List (Clause D) → Option (List String)
  | [] => some []
  | .mk _ b :: cs => (actsProds b).bind fun x => (clausesProds cs).map (x ++ ·)
end

/-- A name a block with producers `ps` may queue. -/
def Allowed (ps : List String) (n : String) : Prop :=
  n ∈ ps ∨ n = "error.execution" ∨ n = "error.communication"

/-- `st'` is `st` with events appended whose names satisfy `P`. -/
def Grows (P : String → Prop) (st st' : ExState D) : Prop :=
  ∃ new, st'.internal = st.internal ++ new ∧ ∀ x ∈ new, P x.name

namespace Grows

variable {P : String → Prop}

theorem refl (st : ExState D) : Grows P st st := ⟨[], by simp, by simp⟩

theorem same {st st' : ExState D} (h : st'.internal = st.internal) : Grows P st st' :=
  ⟨[], by simp [h], by simp⟩

theorem trans {st₁ st₂ st₃ : ExState D} (h₁ : Grows P st₁ st₂) (h₂ : Grows P st₂ st₃) :
    Grows P st₁ st₃ := by
  obtain ⟨n₁, e₁, a₁⟩ := h₁
  obtain ⟨n₂, e₂, a₂⟩ := h₂
  refine ⟨n₁ ++ n₂, by rw [e₂, e₁, List.append_assoc], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact a₁ x hx
  · exact a₂ x hx

theorem mono {Q : String → Prop} {st st' : ExState D} (h : Grows P st st') (hq : ∀ n, P n → Q n) :
    Grows Q st st' := by
  obtain ⟨n, e, a⟩ := h
  exact ⟨n, e, fun x hx => hq _ (a x hx)⟩

theorem enqueue {st : ExState D} {x : Event D.Val} (hx : P x.name) : Grows P st (st.enqueue x) :=
  ⟨[x], rfl, by simpa using hx⟩

theorem raiseError {st : ExState D} (e : DmError) (hx : P "error.execution") :
    Grows P st (st.raiseError e) :=
  enqueue hx

end Grows

/-- Running `m` from any state only appends events whose names satisfy `P`, and a result
satisfies `Q`. -/
def EMQ (P : String → Prop) {α : Type} (m : EM D α) (Q : α → Prop) : Prop :=
  ∀ st, match EM.run m st with
    | (.ok a, st') => Grows P st st' ∧ Q a
    | (.error _, st') => Grows P st st'

/-- Running `m` from any state only appends events whose names satisfy `P`. -/
abbrev EMG (P : String → Prop) {α : Type} (m : EM D α) : Prop := EMQ P m fun _ => True

namespace EMQ

variable {P : String → Prop}

theorem grows {α : Type} {m : EM D α} {Q : α → Prop} (h : EMQ P m Q) (st : ExState D) :
    Grows P st (EM.run m st).2 := by
  have := h st
  revert this
  rcases EM.run m st with ⟨r, st'⟩
  cases r with
  | ok a => exact fun h => h.1
  | error e => exact id

theorem pure' {α : Type} {a : α} {Q : α → Prop} (h : Q a) : EMQ P (pure a : EM D α) Q := fun st => by
  rw [run_pure]; exact ⟨Grows.refl st, h⟩

theorem bind' {α β : Type} {m : EM D α} {f : α → EM D β} {Q : α → Prop} {R : β → Prop}
    (h1 : EMQ P m Q) (h2 : ∀ a, Q a → EMQ P (f a) R) : EMQ P (m >>= f) R := by
  intro st
  have h1s := h1 st
  rw [run_bind]
  rcases hr : EM.run m st with ⟨r, st'⟩
  rw [hr] at h1s
  cases r with
  | error e => exact h1s
  | ok a =>
    have h2s := h2 a h1s.2 st'
    dsimp only
    rcases hr2 : EM.run (f a) st' with ⟨r', st''⟩
    rw [hr2] at h2s
    cases r' with
    | ok b => exact ⟨h1s.1.trans h2s.1, h2s.2⟩
    | error e => exact h1s.1.trans h2s

theorem map' {α β : Type} {m : EM D α} {g : α → β} {Q : α → Prop} {R : β → Prop}
    (h : EMQ P m Q) (hg : ∀ a, Q a → R (g a)) : EMQ P (g <$> m) R := by
  intro st
  rw [run_map]
  have := h st
  revert this
  rcases EM.run m st with ⟨r, st'⟩
  cases r with
  | ok a => exact fun h => ⟨h.1, hg a h.2⟩
  | error e => exact id

theorem mono {α : Type} {m : EM D α} {Q R : α → Prop} (h : EMQ P m Q) (hq : ∀ a, Q a → R a) :
    EMQ P m R := by
  have := map' (g := id) h hq
  simpa using this

theorem weaken {α : Type} {m : EM D α} {Q : α → Prop} (h : EMQ P m Q) : EMG P m :=
  mono h fun _ _ => trivial

theorem dm' {α : Type} (f : D.Store → Except DmError α × D.Store) : EMG P (EM.dm f) := by
  intro st
  rw [run_dm]
  cases (f st.store).1 with
  | ok a => exact ⟨Grows.same rfl, trivial⟩
  | error e => exact Grows.same rfl

theorem throw' {α : Type} {Q : α → Prop} (e : DmError) : EMQ P (throw e : EM D α) Q := fun st => by
  rw [run_throw]; exact Grows.refl st

theorem fail' {α : Type} {Q : α → Prop} : EMQ P (EM.fail : EM D α) Q := throw' _

theorem get' : EMG P (EM.getEx (D := D)) := fun st => by
  rw [run_get]; exact ⟨Grows.refl st, trivial⟩

theorem modify' {g : ExState D → ExState D} (h : ∀ st, Grows P st (g st)) :
    EMG P (EM.modifyEx g) :=
  fun st => by rw [run_modify]; exact ⟨h st, trivial⟩

theorem tryCatch' {α : Type} {m : EM D α} {h : DmError → EM D α} {Q : α → Prop} (h1 : EMQ P m Q)
    (h2 : ∀ e, EMQ P (h e) Q) : EMQ P (tryCatch m h) Q := by
  intro st
  have h1s := h1 st
  rw [run_tryCatch]
  rcases hr : EM.run m st with ⟨r, st'⟩
  rw [hr] at h1s
  cases r with
  | ok a => exact h1s
  | error e =>
    have h2s := h2 e st'
    dsimp only
    rcases hr2 : EM.run (h e) st' with ⟨r', st''⟩
    rw [hr2] at h2s
    cases r' with
    | ok b => exact ⟨h1s.trans h2s.1, h2s.2⟩
    | error e' => exact h1s.trans h2s

theorem mapM' {α β : Type} {f : α → EM D β} : ∀ {l : List α}, (∀ x ∈ l, EMG P (f x)) →
    EMG P (l.mapM f)
  | [], _ => by simpa using (pure' trivial : EMG P (pure ([] : List β)))
  | x :: l, h => by
    simp only [List.mapM_cons]
    exact bind' (h x (List.mem_cons_self ..)) fun _ _ =>
      bind' (mapM' fun y hy => h y (List.mem_cons_of_mem _ hy)) fun _ _ => pure' trivial

end EMQ

/-! ## Content -/

section
variable (ctx : Ctx)

theorem evalLitOrExpr_g {P : String → Prop} (x : LitOrExpr D) : EMG P (evalLitOrExpr ctx x) := by
  cases x with
  | lit s => exact EMQ.pure' trivial
  | expr e =>
    refine EMQ.bind' (EMQ.dm' _) fun v _ => ?_
    split
    · exact EMQ.pure' trivial
    · exact EMQ.fail'

theorem evalOpt_g {P : String → Prop} (o : Option (LitOrExpr D)) : EMG P (evalOpt ctx o) := by
  cases o with
  | none => exact EMQ.pure' trivial
  | some x => exact EMQ.map' (evalLitOrExpr_g ctx x) fun _ _ => trivial

theorem evalContent_g {P : String → Prop} (ct : Content D) : EMG P (evalContent ctx ct) := by
  unfold evalContent
  split <;> first | exact EMQ.dm' _ | exact EMQ.pure' trivial

theorem evalParam_g {P : String → Prop} (p : Param D) : EMG P (evalParam ctx p) := by
  unfold evalParam
  split
  · exact EMQ.bind' (EMQ.dm' _) fun _ _ => EMQ.pure' trivial
  · exact EMQ.bind' (EMQ.dm' _) fun _ _ => EMQ.pure' trivial

theorem evalPayload_g {P : String → Prop} (nl : List D.Loc) (ps : List (Param D))
    (ct : Option (Content D)) : EMG P (evalPayload ctx nl ps ct) := by
  unfold evalPayload
  split
  · exact EMQ.bind' (evalContent_g ctx _) fun _ _ => EMQ.pure' trivial
  · split
    · exact EMQ.pure' trivial
    · refine EMQ.bind' (EMQ.mapM' fun l _ => EMQ.bind' (EMQ.dm' _) fun _ _ => EMQ.pure' trivial) fun _ _ => ?_
      exact EMQ.bind' (EMQ.mapM' fun p _ => evalParam_g ctx p) fun _ _ => EMQ.pure' trivial

theorem freshSendId_g {P : String → Prop} : EMG P (freshSendId (D := D)) := by
  intro st
  exact ⟨Grows.same rfl, trivial⟩

theorem freshInvokeId_g {P : String → Prop} (n : String) : EMG P (freshInvokeId (D := D) n) := by
  intro st
  exact ⟨Grows.same rfl, trivial⟩

theorem foreachItems_g {P : String → Prop} (arr : D.Expr) : EMG P (foreachItems ctx arr) := by
  unfold foreachItems
  refine EMQ.bind' (EMQ.dm' _) fun v _ => ?_
  split
  · exact EMQ.pure' trivial
  · exact EMQ.throw' _

theorem bindItem_g {P : String → Prop} (item : D.Loc) (index : Option D.Loc) (v : D.Val) (k : Nat) :
    EMG P (bindItem item index v k) := by
  unfold bindItem
  refine EMQ.bind' (EMQ.dm' _) fun _ _ => ?_
  cases index with
  | none => exact EMQ.pure' trivial
  | some l => exact EMQ.dm' _

/-- The name a `<send>` gives its event. -/
theorem eventName_q {P : String → Prop} (o : Option (LitOrExpr D)) :
    EMQ P ((·.getD "") <$> evalOpt ctx o) fun ev => ∀ ns, eventNames o = some ns → ev ∈ ns := by
  cases o with
  | none =>
    refine EMQ.map' (EMQ.pure' (Q := fun a : Option String => a = none) rfl) ?_
    rintro a rfl ns hns
    simp only [eventNames, Option.some.injEq] at hns
    subst hns
    simp
  | some x =>
    cases x with
    | lit n =>
      refine EMQ.map' (Q := fun a : Option String => a = some n)
        (EMQ.map' (EMQ.pure' (Q := fun a : String => a = n) rfl) fun a ha => by rw [ha]) ?_
      rintro a rfl ns hns
      simp only [eventNames, Option.some.injEq] at hns
      subst hns
      simp
    | expr e =>
      refine EMQ.map' (Q := fun _ => True) (EMQ.map' (evalLitOrExpr_g ctx _) fun _ _ => trivial) ?_
      intro _ _ ns hns
      simp [eventNames] at hns

/-- A `<send>` whose target evaluates to `#_internal` names its event statically. -/
theorem target_q {P : String → Prop} (s : Send D) :
    EMQ P (evalOpt ctx s.target) fun t => t = some "#_internal" → sendProds s = eventNames s.event := by
  unfold sendProds
  cases s.target with
  | none =>
    refine EMQ.pure' ?_
    intro h
    cases h
  | some x =>
    cases x with
    | lit t =>
      refine EMQ.map' (EMQ.pure' (Q := fun a : String => a = t) rfl) ?_
      rintro a rfl h
      simp only [Option.some.injEq] at h
      subst h
      simp
    | expr e =>
      exact EMQ.map' (evalLitOrExpr_g ctx _) fun _ _ _ => rfl

theorem sendRest_g {s : Send D} {ps : List String} (h : sendProds s = some ps) (sid : String)
    (exposed : Bool) : EMG (Allowed ps) (sendRest ctx s sid exposed) := by
  unfold sendRest
  dsimp only
  refine EMQ.bind' (eventName_q ctx s.event) fun ev hev => ?_
  refine EMQ.bind' (target_q ctx s) fun target ht => ?_
  refine EMQ.bind' (evalOpt_g ctx s.type) fun type _ => ?_
  split
  rotate_left
  refine EMQ.bind' (evalLitOrExpr_g ctx _) fun t _ => ?_
  split
  refine EMQ.bind' (EMQ.pure' (Q := fun _ => True) trivial) fun delay _ => ?_
  rotate_left
  refine EMQ.bind' (EMQ.fail' (Q := fun _ => True)) fun delay _ => ?_
  rotate_left
  refine EMQ.bind' (EMQ.pure' (Q := fun _ => True) trivial) fun delay _ => ?_
  all_goals
    refine EMQ.bind' (evalPayload_g ctx _ _ _) fun data _ => ?_
    split
    · refine EMQ.bind' (EMQ.fail' (Q := fun _ => True)) fun _ _ => ?_
      split
      · rename_i hc
        refine EMQ.modify' fun st => Grows.enqueue (Or.inl ?_)
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rw [ht hc.1] at h
        exact hev ps h
      · refine EMQ.modify' fun st => ?_
        split
        · exact Grows.same rfl
        · exact Grows.enqueue (Or.inr (Or.inr rfl))
    · split
      · rename_i hc
        refine EMQ.modify' fun st => Grows.enqueue (Or.inl ?_)
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rw [ht hc.1] at h
        exact hev ps h
      · refine EMQ.modify' fun st => ?_
        split
        · exact Grows.same rfl
        · exact Grows.enqueue (Or.inr (Or.inr rfl))

theorem evalSend_g {s : Send D} {ps : List String} (h : sendProds s = some ps) :
    EMG (Allowed ps) (evalSend ctx s) := by
  unfold evalSend
  dsimp only
  have hk : ∀ (x : String × Bool), EMG (Allowed ps) (match x with
      | (sid, exposed) => tryCatch (sendRest ctx s sid exposed) fun e =>
        throw { message := e.message, sendid := some sid }) := by
    rintro ⟨sid, exposed⟩
    exact EMQ.tryCatch' (sendRest_g ctx h _ _) fun _ => EMQ.throw' _
  split
  · exact EMQ.bind' (EMQ.pure' (Q := fun _ => True) trivial) fun x _ => hk x
  · exact EMQ.bind' freshSendId_g fun _ _ =>
      EMQ.bind' (EMQ.pure' (Q := fun _ => True) trivial) fun x _ => hk x
  · refine EMQ.bind' freshSendId_g fun i _ => ?_
    refine EMQ.bind' (EMQ.tryCatch' (EMQ.dm' _) fun _ => EMQ.throw' _) fun _ _ =>
      EMQ.bind' (EMQ.pure' (Q := fun _ => True) trivial) fun x _ => hk x

theorem evalAtomic_g {a : Action D} {ps : List String} (h : actProds a = some ps) :
    EMG (Allowed ps) (evalAtomic ctx a) := by
  cases a with
  | raise n =>
    simp only [actProds, Option.some.injEq] at h
    subst h
    exact EMQ.modify' fun st => Grows.enqueue (Or.inl (by simp))
  | log label expr =>
    simp only [evalAtomic]
    split
    · refine EMQ.bind' (EMQ.pure' (Q := fun _ => True) trivial) fun _ _ => ?_
      exact EMQ.modify' fun st => Grows.same rfl
    · refine EMQ.bind' (EMQ.map' (R := fun _ => True) (EMQ.dm' _) fun _ _ => trivial) fun _ _ => ?_
      exact EMQ.modify' fun st => Grows.same rfl
  | assign l c => exact EMQ.bind' (evalContent_g ctx _) fun _ _ => EMQ.dm' _
  | script e => exact EMQ.bind' (EMQ.dm' _) fun _ _ => EMQ.pure' trivial
  | send s => exact evalSend_g ctx h
  | cancel x => exact EMQ.bind' (evalLitOrExpr_g ctx _) fun _ _ => EMQ.modify' fun st => Grows.same rfl
  | foreign _ => exact EMQ.pure' trivial
  | cond _ => exact EMQ.pure' trivial
  | foreach _ _ _ _ => exact EMQ.pure' trivial

theorem runEM_g {ps : List String} {m : EM D Unit} (h : EMG (Allowed ps) m) (st : ExState D) :
    Grows (Allowed ps) st (runEM m st).1 := by
  have := h st
  unfold runEM
  revert this
  rcases EM.run m st with ⟨r, st'⟩
  cases r with
  | ok a => exact fun h' => h'.1
  | error e => exact fun h' => h'.trans (Grows.raiseError e (Or.inr (Or.inl rfl)))

theorem allowed_append_left {xs ys : List String} {n : String} (h : Allowed xs n) :
    Allowed (xs ++ ys) n := by
  rcases h with h | h
  · exact Or.inl (List.mem_append_left _ h)
  · exact Or.inr h

theorem allowed_append_right {xs ys : List String} {n : String} (h : Allowed ys n) :
    Allowed (xs ++ ys) n := by
  rcases h with h | h
  · exact Or.inl (List.mem_append_right _ h)
  · exact Or.inr h

theorem actsProds_cons {a : Action D} {as : List (Action D)} {ps : List String}
    (h : actsProds (a :: as) = some ps) :
    ∃ x y, actProds a = some x ∧ actsProds as = some y ∧ ps = x ++ y := by
  simp only [actsProds, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  exact ⟨x, y, hx, hy, rfl⟩

theorem clausesProds_cons {g : Option D.Expr} {b : List (Action D)} {cs : List (Clause D)}
    {ps : List String} (h : clausesProds (.mk g b :: cs) = some ps) :
    ∃ x y, actsProds b = some x ∧ clausesProds cs = some y ∧ ps = x ++ y := by
  simp only [clausesProds, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  exact ⟨x, y, hx, hy, rfl⟩

mutual
theorem execA_g {a : Action D} {st : ExState D} {r : ExState D × Bool}
    (hx : Spec.ExecA ctx a st r) {ps : List String} (h : actProds a = some ps) :
    Grows (Allowed ps) st r.1 :=
  match hx with
  | .atomic _ => runEM_g (evalAtomic_g ctx h) st
  | .cond hc => execC_g hc (by simpa only [actProds] using h)
  | .foreachError (arr := arr) he => by
    have := (foreachItems_g ctx (P := Allowed ps) arr).grows st
    rw [he] at this
    exact this.trans (Grows.raiseError _ (Or.inr (Or.inl rfl)))
  | .foreachOk (arr := arr) he hf => by
    have := (foreachItems_g ctx (P := Allowed ps) arr).grows st
    rw [he] at this
    exact this.trans (execF_g hf (by simpa only [actProds] using h))
theorem execL_g {as : List (Action D)} {st : ExState D} {r : ExState D × Bool}
    (hx : Spec.ExecL ctx as st r) {ps : List String} (h : actsProds as = some ps) :
    Grows (Allowed ps) st r.1 :=
  match hx with
  | .nil => Grows.refl _
  | .consOk h1 h2 => by
    obtain ⟨x, y, hx', hy, rfl⟩ := actsProds_cons h
    exact ((execA_g h1 hx').mono fun _ => allowed_append_left).trans
      ((execL_g h2 hy).mono fun _ => allowed_append_right)
  | .consFail h1 => by
    obtain ⟨x, y, hx', hy, rfl⟩ := actsProds_cons h
    exact (execA_g h1 hx').mono fun _ => allowed_append_left
theorem execC_g {cl : List (Clause D)} {st : ExState D} {r : ExState D × Bool}
    (hx : Spec.ExecC ctx cl st r) {ps : List String} (h : clausesProds cl = some ps) :
    Grows (Allowed ps) st r.1 :=
  match hx with
  | .nil => Grows.refl _
  | .otherwise hl => by
    obtain ⟨x, y, hx', hy, rfl⟩ := clausesProds_cons h
    exact (execL_g hl hx').mono fun _ => allowed_append_left
  | .condError _ => Grows.raiseError (st := { st with store := _ }) _ (Or.inr (Or.inl rfl))
  | .condTrue _ hl => by
    obtain ⟨x, y, hx', hy, rfl⟩ := clausesProds_cons h
    exact (Grows.same rfl).trans ((execL_g hl hx').mono fun _ => allowed_append_left)
  | .condFalse _ hc => by
    obtain ⟨x, y, hx', hy, rfl⟩ := clausesProds_cons h
    exact (Grows.same rfl).trans ((execC_g hc hy).mono fun _ => allowed_append_right)
theorem execF_g {item : D.Loc} {index : Option D.Loc} {body : List (Action D)} {vs : List D.Val}
    {k : Nat} {st : ExState D} {r : ExState D × Bool}
    (hx : Spec.ExecF ctx item index body vs k st r) {ps : List String}
    (h : actsProds body = some ps) : Grows (Allowed ps) st r.1 :=
  match hx with
  | .nil => Grows.refl _
  | .bindFail (v := v) hb => by
    have := runEM_g (ps := ps) (bindItem_g item index v k) st
    rw [hb] at this
    exact this
  | .bodyFail (v := v) hb hl => by
    have := runEM_g (ps := ps) (bindItem_g item index v k) st
    rw [hb] at this
    exact this.trans (execL_g hl h)
  | .bodyOk (v := v) hb hl hf => by
    have := runEM_g (ps := ps) (bindItem_g item index v k) st
    rw [hb] at this
    exact this.trans ((execL_g hl h).trans (execF_g hf h))
end

/-- **A block only appends to the internal queue**, and only events its producers name or
errors. -/
theorem execBlock_grows {b : List (Action D)} {ps : List String} (h : actsProds b = some ps)
    (st : ExState D) : Grows (Allowed ps) st (execBlock ctx b st) :=
  execL_g ctx (Spec.execActs_rel ctx b st) h

theorem evalData_g {P : String → Prop} (d : DataDecl D) : EMG P (evalData ctx d) := by
  unfold evalData
  split
  · exact EMQ.map' (EMQ.dm' _) fun _ _ => trivial
  · exact EMQ.map' (evalContent_g ctx _) fun _ _ => trivial
  · exact EMQ.pure' trivial

theorem evalDone_g {P : String → Prop} (dd : Option (DoneData D)) : EMG P (evalDone ctx dd) := by
  cases dd with
  | none => exact EMQ.pure' trivial
  | some dd => exact evalPayload_g ctx _ _ _

theorem evalIdSpec_g {P : String → Prop} {fresh : EM D String} (hf : EMG P fresh) (i : IdSpec D) :
    EMG P (evalIdSpec ctx fresh i) := by
  cases i with
  | lit i => exact EMQ.pure' trivial
  | none => exact EMQ.bind' hf fun _ _ => EMQ.pure' trivial
  | loc l => exact EMQ.bind' hf fun _ _ => EMQ.bind' (EMQ.dm' _) fun _ _ => EMQ.pure' trivial

theorem attempt_g {P : String → Prop} {α : Type} {m : EM D α} (h : EMG P m) :
    EMG P (EM.attempt m) :=
  EMQ.tryCatch' (EMQ.map' h fun _ _ => trivial) fun _ => EMQ.pure' trivial

theorem evalInvoke_g {P : String → Prop} (inv : Invoke D) (sid : String) :
    EMG P (evalInvoke ctx inv sid) := by
  have hc : EMG P (match inv.content with
      | none => pure none
      | some (.markup m) => pure (some (D.ofString (markupText m)))
      | some ct => some <$> evalContent ctx ct : EM D (Option D.Val)) := by
    split
    · exact EMQ.pure' trivial
    · exact EMQ.pure' trivial
    · exact EMQ.map' (evalContent_g ctx _) fun _ _ => trivial
  unfold evalInvoke
  refine EMQ.bind' (evalIdSpec_g ctx (freshInvokeId_g sid) _) fun x _ => ?_
  rcases x with ⟨id, _⟩
  refine EMQ.bind' (attempt_g (evalOpt_g ctx _)) fun ty _ => ?_
  refine EMQ.bind' (attempt_g (evalOpt_g ctx _)) fun sr _ => ?_
  refine EMQ.bind' (attempt_g hc) fun ct _ => ?_
  refine EMQ.bind' (attempt_g (evalPayload_g ctx _ _ _)) fun dt _ => ?_
  rcases dt with e | dt <;> rcases ct with e | ct <;> rcases sr with e | sr <;>
    rcases ty with e | ty
  all_goals (try simp only [isFail, Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte])
  all_goals (repeat' split)
  all_goals first
    | exact EMQ.throw' _
    | exact EMQ.fail'
    | exact EMQ.pure' (Q := fun _ => True) trivial

end

end Harel.Termination
