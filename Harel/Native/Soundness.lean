import Harel.Native.Check

/-!
# Type soundness of typed charts

The invariant of a typed session (`SessionTyped`): its data items have their declared types,
`_event` is `null` or an event, its internal queue holds only conforming events and none of them
is an `error.execution` caused by a type fault, and the effects it produced conform.

Executable content keeps the invariant: every datamodel operation a well-typed action performs
returns a value of its static type or fails with a value fault (`exec_sound`), so every
`error.execution` it queues is free of type faults, and every event it raises or sends conforms
to its signature. The chart-level obligations of `Harel.Core.Preserves` follow, and
`Harel.Core.Spec.macrostep_preserves` lifts them to `Typing.macrostep_sound`.
-/

namespace Harel.Native.Typing

open Harel.Core Harel.Native

/-! ## Running `EM` -/

section
variable {D : Datamodel}

theorem run_bind {α β : Type} (m : EM D α) (f : α → EM D β) (st : ExState D) :
    EM.run (m >>= f) st = match EM.run m st with
      | (.ok a, st') => EM.run (f a) st'
      | (.error e, st') => (.error e, st') := by
  simp only [EM.run, ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind]
  rcases h : m st with ⟨r, st'⟩
  cases r <;> rfl

theorem run_pure {α : Type} (a : α) (st : ExState D) : EM.run (pure a : EM D α) st = (.ok a, st) :=
  rfl

theorem run_dm {α : Type} (f : D.Store → Except DmError α × D.Store) (st : ExState D) :
    EM.run (EM.dm f) st = ((f st.store).1, { st with store := (f st.store).2 }) := rfl

theorem run_modify (g : ExState D → ExState D) (st : ExState D) :
    EM.run (EM.modifyEx g) st = (.ok (), g st) := rfl

theorem run_get (st : ExState D) : EM.run EM.getEx st = (.ok st, st) := rfl

theorem run_throw {α : Type} (e : DmError) (st : ExState D) :
    EM.run (throw e : EM D α) st = (.error e, st) := rfl

theorem run_tryCatch {α : Type} (m : EM D α) (h : DmError → EM D α) (st : ExState D) :
    EM.run (tryCatch m h) st = match EM.run m st with
      | (.ok a, st') => (.ok a, st')
      | (.error e, st') => EM.run (h e) st' := by
  show (tryCatchThe DmError m h) st = _
  simp only [tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.mk, bind,
    StateT.bind, EM.run, ExceptT.run]
  rcases hm : m st with ⟨r, st'⟩
  cases r <;> rfl

theorem run_map {α β : Type} (g : α → β) (m : EM D α) (st : ExState D) :
    EM.run (g <$> m) st = match EM.run m st with
      | (.ok a, st') => (.ok (g a), st')
      | (.error e, st') => (.error e, st') := by
  simp only [EM.run, ExceptT.run, Functor.map, ExceptT.map, ExceptT.mk, bind, StateT.bind]
  rcases hm : m st with ⟨r, st'⟩
  cases r <;> rfl

end

/-! ## Conforming events and benign errors -/

/-- An error that is not a type fault: its message does not start with `type error: `. -/
def Benign (e : DmError) : Prop := ∀ r, e.message ≠ "type error: " ++ r

/-- An `error.execution` event raised by a type fault. -/
def TypeFault (ev : Event Value) : Prop :=
  ∃ (e : DmError) (r : String), ev = errorEventOf (D := Native) e ∧ e.message = "type error: " ++ r

/-- Data `d` of an event named `n` conforms to every signature declared for a descriptor that
matches `n`. -/
def PayloadOk (T : Sig) (n : String) (d : Option Value) : Prop :=
  ∀ p ∈ T.events, descMatches p.1 n = true → p.2.admits (d.getD .null) = true

/-- A conforming event: its data conforms to its signatures, and it is not raised by a type
fault. -/
def Conforms (T : Sig) (ev : Event Value) : Prop := PayloadOk T ev.name ev.data ∧ ¬ TypeFault ev

/-- A conforming effect: sent and forwarded events conform. -/
def EffOk (T : Sig) : Effect Value → Prop
  | .send n _ _ _ _ d _ => PayloadOk T n d
  | .forward _ e => Conforms T e
  | _ => True

/-- What a payload described statically evaluates to. -/
def PSound : PTy → Option Value → Prop
  | .none, d => d = none
  | .const v, d => d = some v
  | .ty π, d => ∃ v, d = some v ∧ π.admits v = true

theorem fits_admits {p : PTy} {d : Option Value} {τ : Ty} (hf : p.fits τ = true) (hp : PSound p d) :
    τ.admits (d.getD .null) = true := by
  cases p with
  | none => simp only [PSound] at hp; subst hp; exact hf
  | const v => simp only [PSound] at hp; subst hp; exact hf
  | ty π =>
    obtain ⟨v, rfl, hv⟩ := hp
    exact Ty.sub_sound τ π v hf hv

theorem fitsName_ok {T : Sig} {n : String} {p : PTy} {d : Option Value}
    (hf : T.fitsName n p = true) (hp : PSound p d) : PayloadOk T n d := by
  intro q hq hm
  have := List.all_eq_true.mp hf q hq
  simp only [hm, Bool.not_true, Bool.false_or] at this
  exact fits_admits this hp

theorem fitsAll_ok {T : Sig} (n : String) {p : PTy} {d : Option Value}
    (hf : T.fitsAll p = true) (hp : PSound p d) : PayloadOk T n d := by
  intro q hq _
  exact fits_admits (List.all_eq_true.mp hf q hq) hp

theorem typeError_ne {r m : String} (h : m.toList.head? ≠ some 't') : m ≠ "type error: " ++ r := by
  intro e
  apply h
  rw [e]
  simp [String.toList_append]

theorem benign_err {f : Fault} (h : f.IsValue) : Benign (err f) := by
  intro r
  cases f with
  | type m => exact h.elim
  | divZero => exact typeError_ne (by decide)
  | outOfRange i =>
    apply typeError_ne
    show ("index " ++ toString i ++ " is out of range").toList.head? ≠ some 't'
    simp [String.toList_append]
  | undeclared n =>
    apply typeError_ne
    show ("'" ++ n ++ "' is not declared").toList.head? ≠ some 't'
    simp [String.toList_append]

theorem benign_fail : Benign { message := "execution error" } := fun _ => typeError_ne (by decide)

theorem benign_sendid {e : DmError} (h : Benign e) (s : Option String) : Benign { e with sendid := s } :=
  h

theorem errorEventOf_inj {e e' : DmError} (h : errorEventOf (D := Native) e = errorEventOf e') :
    e.message = e'.message := by
  have h1 := congrArg Event.data h
  change some (Value.record [("kind", .str "execution"), ("message", .str e.message)]) =
    some (Value.record [("kind", .str "execution"), ("message", .str e'.message)]) at h1
  simpa using h1

theorem not_typeFault_error {e : DmError} (h : Benign e) : ¬ TypeFault (errorEventOf (D := Native) e) := by
  rintro ⟨e', r, he, hm⟩
  exact h r (errorEventOf_inj he ▸ hm)

/-- An event that is not a platform event is not raised by a fault. -/
theorem not_typeFault_type {ev : Event Value} (h : ev.type ≠ .platform) : ¬ TypeFault ev := by
  rintro ⟨e, r, rfl, -⟩
  exact h rfl

/-- An event not named `error.execution` is not raised by a fault. -/
theorem not_typeFault_name {ev : Event Value} (h : ev.name ≠ "error.execution") : ¬ TypeFault ev := by
  rintro ⟨e, r, rfl, -⟩
  exact h rfl

theorem conforms_error {T : Sig} {e : DmError} (hT : T.fitsName "error.execution" (.ty errorTy) = true)
    (h : Benign e) : Conforms T (errorEventOf (D := Native) e) := by
  refine ⟨fitsName_ok hT ⟨_, rfl, ?_⟩, not_typeFault_error h⟩
  simp [errorTy, Native, Ty.admits, Ty.admitsFields, lookupField]

theorem conforms_comm {T : Sig} (sid : String)
    (hT : T.fitsName "error.communication" (.ty commTy) = true) :
    Conforms T (commErrorEvent (D := Native) sid) := by
  refine ⟨fitsName_ok hT ⟨_, rfl, ?_⟩, not_typeFault_name (by simp [commErrorEvent])⟩
  simp [commTy, Native, Ty.admits, Ty.admitsFields, lookupField]

theorem done_name_ne (id : String) : "done.state." ++ id ≠ "error.execution" := by
  intro h
  have := congrArg (fun s => s.toList.head?) h
  simp [String.toList_append] at this

/-- Setting a data item to a value of its declared type keeps the store typed. -/
theorem _root_.Harel.Native.StoreOk.setField {Γ : List (String × Ty)} {s : Store} (hs : StoreOk Γ s) {x : String}
    {w : Value} (hw : ∀ τ, lookupTy x Γ = some τ → τ.admits w = true) :
    StoreOk Γ { s with data := Harel.Native.setField x w s.data } := by
  refine ⟨fun y τ v hy hv => ?_, hs.params, hs.name⟩
  dsimp only at hv
  by_cases hyx : y = x
  · subst hyx
    rw [lookupField_setField_self] at hv
    simp only [Option.some.injEq] at hv
    exact hv ▸ hw τ hy
  · rw [lookupField_setField_ne _ hyx] at hv
    exact hs.data y τ v hy hv

/-! ## The invariant of executable content -/

/-- The invariant of executable content running with `_event` bound to `E` of type
`eventTy ρ`. -/
structure Inv (T : Sig) (ρ : Option Ty) (E : Value) (st : ExState Native) : Prop where
  errors : T.fitsName "error.execution" (.ty errorTy) = true
  comm : T.fitsName "error.communication" (.ty commTy) = true
  store : StoreOk T.data st.store
  event : st.store.event = E
  fits : (eventTy ρ).admits E = true
  queue : ∀ x ∈ st.internal, Conforms T x
  effects : ∀ x ∈ st.effects, EffOk T x

variable {T : Sig} {ρ : Option Ty} {E : Value}

theorem Inv.enqueue {st : ExState Native} (h : Inv T ρ E st) {x : Event Value} (hx : Conforms T x) :
    Inv T ρ E (st.enqueue x) :=
  { h with
    queue := fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · exact h.queue y hy
      · cases hy with
        | head => exact hx
        | tail _ h' => cases h' }

theorem Inv.raiseError {st : ExState Native} (h : Inv T ρ E st) {e : DmError} (he : Benign e) :
    Inv T ρ E (st.raiseError e) :=
  h.enqueue (conforms_error h.errors he)

theorem Inv.emit {st : ExState Native} (h : Inv T ρ E st) {f : Effect Value} (hf : EffOk T f) :
    Inv T ρ E (st.emit f) :=
  { h with
    effects := fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · exact h.effects y hy
      · cases hy with
        | head => exact hf
        | tail _ h' => cases h' }

theorem Inv.withStore {st : ExState Native} (h : Inv T ρ E st) {s : Store} (hs : StoreOk T.data s)
    (he : s.event = st.store.event) : Inv T ρ E { st with store := s } :=
  { h with store := hs, event := he.trans h.event }

/-- Two lists related pairwise. -/
inductive All2 {α β : Type} (Q : α → β → Prop) : List α → List β → Prop where
  | nil : All2 Q [] []
  | cons {a b as bs} : Q a b → All2 Q as bs → All2 Q (a :: as) (b :: bs)

/-! ## Hoare triples for `EM` -/

/-- Running `m` from a state satisfying `Inv` keeps it, returns a result satisfying `Q`, or fails
with a benign error. -/
def EMOk (T : Sig) (ρ : Option Ty) (E : Value) {α : Type} (m : EM Native α) (Q : α → Prop) : Prop :=
  ∀ st, Inv T ρ E st → match EM.run m st with
    | (.ok a, st') => Inv T ρ E st' ∧ Q a
    | (.error e, st') => Inv T ρ E st' ∧ Benign e

namespace EMOk

theorem pure' {α : Type} {a : α} {Q : α → Prop} (h : Q a) : EMOk T ρ E (pure a) Q :=
  fun st hj => by rw [run_pure]; exact ⟨hj, h⟩

theorem bind' {α β : Type} {m : EM Native α} {f : α → EM Native β} {Q : α → Prop} {R : β → Prop}
    (h1 : EMOk T ρ E m Q) (h2 : ∀ a, Q a → EMOk T ρ E (f a) R) : EMOk T ρ E (m >>= f) R := by
  intro st hj
  have := h1 st hj
  rw [run_bind]
  rcases hr : EM.run m st with ⟨r, st'⟩
  rw [hr] at this
  cases r with
  | ok a => exact h2 _ this.2 _ this.1
  | error e => exact this

theorem map' {α β : Type} {m : EM Native α} {g : α → β} {Q : α → Prop} {R : β → Prop}
    (h : EMOk T ρ E m Q) (hg : ∀ a, Q a → R (g a)) : EMOk T ρ E (g <$> m) R := by
  intro st hj
  have := h st hj
  rw [run_map]
  rcases hr : EM.run m st with ⟨r, st'⟩
  rw [hr] at this
  cases r with
  | ok a => exact ⟨this.1, hg _ this.2⟩
  | error e => exact this

theorem mono {α : Type} {m : EM Native α} {Q R : α → Prop} (h : EMOk T ρ E m Q)
    (hq : ∀ a, Q a → R a) : EMOk T ρ E m R := by
  intro st hj
  have := h st hj
  rcases hr : EM.run m st with ⟨r, st'⟩
  rw [hr] at this
  cases r with
  | ok a => exact ⟨this.1, hq _ this.2⟩
  | error e => exact this

theorem fail' {α : Type} {Q : α → Prop} : EMOk T ρ E (EM.fail : EM Native α) Q :=
  fun st hj => by rw [EM.fail, run_throw]; exact ⟨hj, benign_fail⟩

theorem throw' {α : Type} {Q : α → Prop} {e : DmError} (he : Benign e) :
    EMOk T ρ E (throw e : EM Native α) Q :=
  fun st hj => by rw [run_throw]; exact ⟨hj, he⟩

theorem modify' {g : ExState Native → ExState Native} (h : ∀ st, Inv T ρ E st → Inv T ρ E (g st)) :
    EMOk T ρ E (EM.modifyEx g) fun _ => True :=
  fun st hj => by rw [run_modify]; exact ⟨h st hj, trivial⟩

theorem get' : EMOk T ρ E EM.getEx fun _ => True :=
  fun st hj => by rw [run_get]; exact ⟨hj, trivial⟩

/-- Rewriting a failure's `sendid` keeps it benign. -/
theorem withSendid {α : Type} {m : EM Native α} {Q : α → Prop} (h : EMOk T ρ E m Q) (s : Option String) :
    EMOk T ρ E (tryCatch m fun e => throw { e with sendid := s }) Q := by
  intro st hj
  have := h st hj
  rw [run_tryCatch]
  rcases hr : EM.run m st with ⟨r, st'⟩
  rw [hr] at this
  cases r with
  | ok a => exact this
  | error e => simp only [run_throw]; exact ⟨this.1, benign_sendid this.2 s⟩

theorem mapM' {α β : Type} {f : α → EM Native β} {Q : α → β → Prop} :
    ∀ {l : List α}, (∀ x ∈ l, EMOk T ρ E (f x) (Q x)) →
      EMOk T ρ E (l.mapM f) fun rs => All2 Q l rs
  | [], _ => by simp only [List.mapM_nil]; exact pure' .nil
  | x :: l, h => by
    simp only [List.mapM_cons]
    refine bind' (h x (List.mem_cons_self ..)) fun b hb => ?_
    refine bind' (mapM' fun y hy => h y (List.mem_cons_of_mem _ hy)) fun bs hbs => ?_
    exact pure' (.cons hb hbs)

end EMOk

/-! ## Datamodel operations -/

theorem Inv.congr {st st' : ExState Native} (h : Inv T ρ E st) (hs : st'.store = st.store)
    (hi : st'.internal = st.internal) (he : st'.effects = st.effects) : Inv T ρ E st' :=
  ⟨h.errors, h.comm, hs ▸ h.store, hs ▸ h.event, h.fits, hi ▸ h.queue, he ▸ h.effects⟩

theorem Inv.eventTy {st : ExState Native} (h : Inv T ρ E st) :
    (eventTy ρ).admits st.store.event = true := h.event ▸ h.fits

section ops
variable (ctx : Ctx)

theorem evalE_sound {s : Store} (hs : StoreOk T.data s) (he : (eventTy ρ).admits s.event = true)
    {e : Expr} {τ : Ty} (h : exprTy T.data ρ e = some τ) :
    match evalE s ctx e with
    | .ok v => τ.admits v = true
    | .error d => Benign d := by
  unfold exprTy at h
  unfold evalE
  split at h
  · rename_i a ha
    rw [ha]
    have := eval_sound ctx hs he a τ h
    simp only
    cases hv : eval s ctx a with
    | ok v => rw [hv] at this; exact this
    | error f => rw [hv] at this; exact benign_err this
  · simp at h

theorem run_evalExpr (e : Expr) (st : ExState Native) :
    EM.run (EM.dm (Native.evalExpr · ctx e)) st = (evalE st.store ctx e, st) := rfl

theorem evalExpr_ok {e : Expr} {τ : Ty} (h : exprTy T.data ρ e = some τ) :
    EMOk T ρ E (EM.dm (Native.evalExpr · ctx e)) (τ.admits · = true) := by
  intro st hj
  rw [run_evalExpr]
  have := evalE_sound ctx hj.store hj.eventTy h
  revert this
  cases evalE st.store ctx e with
  | ok v => exact fun h' => ⟨hj, h'⟩
  | error d => exact fun h' => ⟨hj, h'⟩

/-- A typed condition is a Boolean or fails benignly, and leaves the store as it was. -/
theorem evalCond_sound {s : Store} (hs : StoreOk T.data s) (he : (eventTy ρ).admits s.event = true)
    {g : Expr} {τ : Ty} (h : exprTy T.data ρ g = some τ) (hb : τ.sub .bool = true) :
    (Native.evalCond s ctx g).2 = s ∧ ∀ e, (Native.evalCond s ctx g).1 = .error e → Benign e := by
  refine ⟨rfl, fun e he' => ?_⟩
  have := evalE_sound ctx hs he h
  change (do
    match ← evalE s ctx g with
    | .bool b => return b
    | v => throw (tyError s!"condition '{g.src}' is {v}, not a Boolean") : Except DmError Bool) =
      .error e at he'
  revert this he'
  cases evalE s ctx g with
  | ok v =>
    intro hv he'
    obtain ⟨b, rfl⟩ := (admits_bool_iff _).mp (Ty.sub_sound _ _ _ hb hv)
    simp [bind, Except.bind, pure, Except.pure] at he'
  | error d =>
    intro hv he'
    simp only [bind, Except.bind, Except.error.injEq] at he'
    exact he' ▸ hv

theorem locPath_ok {l : Loc} {p : Path} (h : l.path = .ok p) : locPath l = .ok p := by
  simp [locPath, h, Except.mapError]

theorem read_eq {s : Store} {l : Loc} {p : Path} (hp : l.path = .ok p) :
    Native.read s ctx l = ((readPath s ctx p).mapError err, s) := by
  simp [Native, locPath, hp, Except.mapError, bind, Except.bind]

theorem assign_eq {s : Store} {l : Loc} {p : Path} {w : Value} (hp : l.path = .ok p) :
    Native.assign s ctx l w = (match (assignPath s ctx p w).mapError err with
      | Except.ok s' => (Except.ok (), s')
      | Except.error e => (Except.error e, s)) := by
  simp [Native, locPath, hp, Except.mapError, bind, Except.bind]
  rfl

theorem bindLoc_eq {s : Store} {l : Loc} {p : Path} {w : Value} (hp : l.path = .ok p)
    (hs : sysVar s p.base = none) :
    Native.bindLoc s l w = (if p.steps.isEmpty then (Except.ok (), { s with data := setField p.base w s.data })
        else match (assignPath s ⟨fun _ => false⟩ p w).mapError err with
          | Except.ok s' => (Except.ok (), s')
          | Except.error e => (Except.error e, s)) := by
  simp [Native, locPath, hp, Except.mapError, hs]
  rfl

theorem read_ok {l : Loc} {τ : Ty} (h : locReadTy T.data ρ l = some τ) :
    EMOk T ρ E (EM.dm (Native.read · ctx l)) (τ.admits · = true) := by
  intro st hj
  rw [run_dm]
  unfold locReadTy at h
  split at h
  · rename_i p hp
    have := readPath_sound ctx hj.store hj.eventTy h
    rw [read_eq ctx hp]
    revert this
    cases readPath st.store ctx p with
    | ok v => exact fun h' => ⟨hj, h'⟩
    | error f => exact fun h' => ⟨hj, benign_err h'⟩
  · simp at h

/-- Assigning a value of the location's type keeps the invariant. -/
theorem assign_ok {l : Loc} {τ : Ty} {w : Value} (h : locAssignTy T.data ρ l = some τ)
    (hw : τ.admits w = true) : EMOk T ρ E (EM.dm (Native.assign · ctx l w)) fun _ => True := by
  intro st hj
  rw [run_dm]
  unfold locAssignTy at h
  split at h
  · rename_i p hp
    have := assignPath_sound ctx hj.store hj.eventTy h hw
    rw [assign_eq ctx hp]
    revert this
    cases assignPath st.store ctx p w with
    | ok s' =>
      rintro ⟨hs', he', -, -⟩
      exact ⟨hj.withStore hs' he', trivial⟩
    | error f => exact fun h' => ⟨hj, benign_err h'⟩
  · simp at h

/-- Binding a `<foreach>` item or index to a value of the location's type keeps the invariant. -/
theorem bindLoc_ok {l : Loc} {τ : Ty} {w : Value} (h : locAssignTy T.data ρ l = some τ)
    (hw : τ.admits w = true) : EMOk T ρ E (EM.dm (Native.bindLoc · l w)) fun _ => True := by
  intro st hj
  rw [run_dm]
  unfold locAssignTy at h
  split at h
  · rename_i p hp
    have hsys : sysTy ρ p.base = none := by
      unfold assignTy at h; split at h
      · simp at h
      · rename_i hn; simpa using hn
    have hsys' : sysVar st.store p.base = none := sysTy_none _ hsys
    rw [bindLoc_eq hp hsys']
    by_cases hst : p.steps.isEmpty = true
    · simp only [hst, ↓reduceIte]
      unfold assignTy at h
      simp only [hsys, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_some_iff] at h
      obtain ⟨τb, hτb, hsteps⟩ := h
      have hnil : p.steps = [] := List.isEmpty_iff.mp hst
      rw [hnil] at hsteps
      simp only [stepsTy, Option.some.injEq] at hsteps
      subst hsteps
      refine ⟨hj.withStore (hj.store.setField fun τ hτ => ?_) rfl, trivial⟩
      rw [hτb] at hτ
      simp only [Option.some.injEq] at hτ
      exact hτ ▸ hw
    · simp only [hst, Bool.false_eq_true, ↓reduceIte]
      have := assignPath_sound ⟨fun _ => false⟩ hj.store hj.eventTy h hw
      revert this
      cases assignPath st.store ⟨fun _ => false⟩ p w with
      | ok s' =>
        rintro ⟨hs', he', -, -⟩
        exact ⟨hj.withStore hs' he', trivial⟩
      | error f => exact fun h' => ⟨hj, benign_err h'⟩
  · simp at h

theorem run_evalContentText (t : String) (st : ExState Native) :
    EM.run (EM.dm (Native.evalContent · t)) st = (.ok (contentValue t), st) := rfl

end ops

/-! ## Executable content's evaluations -/

section content
variable (ctx : Ctx)

theorem evalLitOrExpr_ok {x : LitOrExpr Native} (h : strOk T.data ρ x = true) :
    EMOk T ρ E (evalLitOrExpr ctx x) fun _ => True := by
  cases x with
  | lit s => exact EMOk.pure' trivial
  | expr e =>
    simp only [strOk] at h
    obtain ⟨τ, hτ, -⟩ : ∃ τ, exprTy T.data ρ e = some τ ∧ τ.sub .str = true := by
      cases hx : exprTy T.data ρ e with
      | none => simp [hx] at h
      | some τ => exact ⟨τ, rfl, by simpa [hx] using h⟩
    refine EMOk.bind' (evalExpr_ok ctx hτ) fun v _ => ?_
    split
    · exact EMOk.pure' trivial
    · exact EMOk.fail'

theorem evalOpt_ok {o : Option (LitOrExpr Native)} (h : o.all (strOk T.data ρ) = true) :
    EMOk T ρ E (evalOpt ctx o) fun _ => True := by
  cases o with
  | none => exact EMOk.pure' trivial
  | some x =>
    simp only [Option.all_some] at h
    exact EMOk.map' (evalLitOrExpr_ok ctx h) fun _ _ => trivial

theorem evalContent_ok {c : Content Native} {p : PTy} (h : contentTy T.data ρ c = some p) :
    EMOk T ρ E (evalContent ctx c) fun v => PSound p (some v) := by
  cases c with
  | expr e =>
    simp only [contentTy, Option.map_eq_some_iff] at h
    obtain ⟨τ, hτ, rfl⟩ := h
    exact EMOk.mono (evalExpr_ok ctx hτ) fun v hv => ⟨v, rfl, hv⟩
  | text t =>
    simp only [contentTy, Option.some.injEq] at h; subst h
    intro st hj
    exact ⟨hj, rfl⟩
  | markup m =>
    simp only [contentTy, Option.some.injEq] at h; subst h
    intro st hj
    exact ⟨hj, rfl⟩

theorem namelist_ok : ∀ {nl : List Loc} {ts : List (String × Ty)}, namesTy T.data ρ nl = some ts →
    EMOk T ρ E (nl.mapM fun l => do return (Native.locName l, ← EM.dm (Native.read · ctx l)))
      fun r => AdmitsFields ts r
  | [], ts, h => by
    simp only [namesTy, Option.some.injEq] at h; subst h
    exact EMOk.pure' trivial
  | l :: nl, ts, h => by
    simp only [namesTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨τ, hτ, ts', hts', rfl⟩ := h
    simp only [List.mapM_cons]
    have hl : EMOk T ρ E (do return (Native.locName l, ← EM.dm (Native.read · ctx l)))
        (fun r => r.1 = Native.locName l ∧ τ.admits r.2 = true) :=
      EMOk.bind' (read_ok ctx hτ) fun v hv => EMOk.pure' ⟨rfl, hv⟩
    refine EMOk.bind' hl fun r hr => ?_
    refine EMOk.bind' (namelist_ok hts') fun rs hrs => EMOk.pure' ?_
    obtain ⟨r1, r2⟩ := r
    obtain ⟨h1, hv⟩ := hr
    exact ⟨h1.symm, hv, hrs⟩

theorem params_ok : ∀ {ps : List (Param Native)} {ts : List (String × Ty)},
    paramsTy T.data ρ ps = some ts →
    EMOk T ρ E (ps.mapM (evalParam ctx)) fun r => AdmitsFields ts r
  | [], ts, h => by
    simp only [paramsTy, Option.some.injEq] at h; subst h
    exact EMOk.pure' trivial
  | p :: ps, ts, h => by
    simp only [paramsTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨τ, hτ, ts', hts', rfl⟩ := h
    simp only [List.mapM_cons]
    have hp : EMOk T ρ E (evalParam ctx p) fun r => r = (p.name, r.2) ∧ τ.admits r.2 = true := by
      unfold evalParam
      split at hτ
      · rename_i e he
        rw [he]
        exact EMOk.bind' (evalExpr_ok ctx hτ) fun v hv => EMOk.pure' ⟨rfl, hv⟩
      · rename_i l hl
        rw [hl]
        exact EMOk.bind' (read_ok ctx hτ) fun v hv => EMOk.pure' ⟨rfl, hv⟩
    refine EMOk.bind' hp fun r hr => EMOk.bind' (params_ok hts') fun rs hrs => EMOk.pure' ?_
    obtain ⟨hr1, hv⟩ := hr
    rw [hr1]
    exact ⟨rfl, hv, hrs⟩

theorem admitsFields_append : ∀ {ts ts' : List (String × Ty)} {vs vs' : List (String × Value)},
    AdmitsFields ts vs → AdmitsFields ts' vs' → AdmitsFields (ts ++ ts') (vs ++ vs')
  | [], _, [], _, _, h => h
  | (_, _) :: _, _, (_, _) :: _, _, ⟨h1, h2, h3⟩, h => ⟨h1, h2, admitsFields_append h3 h⟩
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim

theorem evalPayload_ok {nl : List Loc} {ps : List (Param Native)} {ct : Option (Content Native)}
    {p : PTy} (h : payloadTy T.data ρ nl ps ct = some p) :
    EMOk T ρ E (evalPayload ctx nl ps ct) (PSound p) := by
  unfold evalPayload
  unfold payloadTy at h
  cases ct with
  | some c =>
    simp only at h
    exact EMOk.bind' (evalContent_ok ctx h) fun v hv => EMOk.pure' hv
  | none =>
    simp only at h ⊢
    split at h
    · rename_i hemp
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true] at hemp
      simp only [hemp.1, hemp.2, Bool.and_self, ↓reduceIte]
      exact EMOk.pure' rfl
    · rename_i hemp
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨nts, hnts, pts, hpts, hk⟩ := h
      split at hk
      · rename_i hn
        simp only [Option.some.injEq] at hk; subst hk
        refine EMOk.bind' (namelist_ok ctx hnts) fun nlv hnl => ?_
        refine EMOk.bind' (params_ok ctx hpts) fun psv hps => EMOk.pure' ?_
        exact ⟨_, rfl, admits_record_of_fields (admitsFields_append hnl hps) hn⟩
      · simp at hk

theorem freshSendId_ok : EMOk T ρ E (freshSendId (D := Native)) fun _ => True := by
  intro st hj
  exact ⟨Inv.congr hj rfl rfl rfl, trivial⟩

theorem freshInvokeId_ok (s : String) : EMOk T ρ E (freshInvokeId (D := Native) s) fun _ => True := by
  intro st hj
  exact ⟨Inv.congr hj rfl rfl rfl, trivial⟩

end content

/-! ## Actions -/

section actions
variable (ctx : Ctx)

theorem runEM_ok {m : EM Native Unit} {Q : Unit → Prop} (h : EMOk T ρ E m Q) {st : ExState Native}
    (hj : Inv T ρ E st) : Inv T ρ E (runEM m st).1 := by
  have := h st hj
  unfold runEM
  revert this
  cases EM.run m st with
  | mk r st' =>
    cases r with
    | ok a => exact fun h' => h'.1
    | error e => exact fun h' => h'.1.raiseError h'.2

/-- Whether a payload of type `p` fits every event a `<send>`'s event attribute may name. -/
def eventFits (T : Sig) (p : PTy) : Option (LitOrExpr Native) → Bool
  | some (.expr _) => T.fitsAll p
  | some (.lit n) => T.fitsName n p
  | none => T.fitsName "" p

theorem eventName_ok {o : Option (LitOrExpr Native)} {p : PTy} (he : o.all (strOk T.data ρ) = true)
    (hp : eventFits T p o = true) :
    EMOk T ρ E ((·.getD "") <$> evalOpt ctx o) fun n => ∀ d, PSound p d → PayloadOk T n d := by
  cases o with
  | none =>
    refine EMOk.map' (EMOk.pure' (Q := fun a : Option String => a = none) rfl) ?_
    intro a ha d hd
    subst ha
    exact fitsName_ok hp hd
  | some x =>
    cases x with
    | lit n =>
      refine EMOk.map' (Q := fun a : Option String => a = some n)
        (EMOk.map' (EMOk.pure' (Q := fun a : String => a = n) rfl) fun a ha => by rw [ha]) ?_
      intro a ha d hd
      subst ha
      exact fitsName_ok hp hd
    | expr e =>
      simp only [Option.all_some] at he
      refine EMOk.map' (Q := fun _ => True)
        (EMOk.map' (evalLitOrExpr_ok ctx he) fun _ _ => trivial) ?_
      intro a _ d hd
      exact fitsAll_ok _ hp hd

theorem sendRest_ok {s : Send Native} (h : sendOk T T.data ρ s = true) (sid : String) (exposed : Bool) :
    EMOk T ρ E (sendRest ctx s sid exposed) fun _ => True := by
  simp only [sendOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hev, htg⟩, hty⟩, hdl⟩, -⟩, hpl⟩ := h
  obtain ⟨p, hp, hfit⟩ : ∃ p, payloadTy T.data ρ s.namelist s.params s.content = some p ∧
      eventFits T p s.event = true := by
    revert hpl
    cases payloadTy T.data ρ s.namelist s.params s.content with
    | none => simp
    | some p =>
      intro h
      refine ⟨p, rfl, ?_⟩
      revert h
      rcases s.event with _ | (_ | _) <;> exact id
  unfold sendRest
  dsimp only
  refine EMOk.bind' (eventName_ok ctx hev hfit) fun ev hev' => ?_
  refine EMOk.bind' (evalOpt_ok ctx htg) fun target _ => ?_
  refine EMOk.bind' (evalOpt_ok ctx hty) fun type _ => ?_
  split
  rotate_left
  rename_i x hx
  rw [hx] at hdl
  simp only [Option.all_some] at hdl
  refine EMOk.bind' (evalLitOrExpr_ok ctx hdl) fun t _ => ?_
  split
  refine EMOk.bind' (EMOk.pure' (Q := fun _ => True) trivial) fun delay _ => ?_
  rotate_left
  refine EMOk.bind' (EMOk.fail' (Q := fun _ => True)) fun delay _ => ?_
  rotate_left
  refine EMOk.bind' (EMOk.pure' (Q := fun _ => True) trivial) fun delay _ => ?_
  all_goals
    refine EMOk.bind' (evalPayload_ok ctx hp) fun data hdata => ?_
    split
    · refine EMOk.bind' (EMOk.fail' (Q := fun _ => True)) fun _ _ => ?_
      split
      · refine EMOk.modify' fun st hj => hj.enqueue ⟨hev' data hdata, not_typeFault_type ?_⟩
        simp
      · refine EMOk.modify' fun st hj => ?_
        split
        · exact Inv.congr (hj.emit (f := .send ev target type sid delay data exposed) (hev' data hdata)) rfl rfl rfl
        · exact hj.enqueue (conforms_comm sid hj.comm)
    · split
      · refine EMOk.modify' fun st hj => hj.enqueue ⟨hev' data hdata, not_typeFault_type ?_⟩
        simp
      · refine EMOk.modify' fun st hj => ?_
        split
        · exact Inv.congr (hj.emit (f := .send ev target type sid delay data exposed) (hev' data hdata)) rfl rfl rfl
        · exact hj.enqueue (conforms_comm sid hj.comm)

theorem evalSend_ok {s : Send Native} (h : sendOk T T.data ρ s = true) :
    EMOk T ρ E (evalSend ctx s) fun _ => True := by
  have hid : idOk T.data ρ s.id = true := by
    simp only [sendOk, Bool.and_eq_true] at h; exact h.1.2
  unfold evalSend
  dsimp only
  have hk : ∀ (x : String × Bool), EMOk T ρ E (match x with
      | (sid, exposed) => tryCatch (sendRest ctx s sid exposed) fun e =>
        throw { message := e.message, sendid := some sid }) fun _ => True := by
    rintro ⟨sid, exposed⟩
    exact EMOk.withSendid (sendRest_ok ctx h _ _) _
  split
  · exact EMOk.bind' (EMOk.pure' (Q := fun _ => True) trivial) fun x _ => hk x
  · exact EMOk.bind' freshSendId_ok fun _ _ =>
      EMOk.bind' (EMOk.pure' (Q := fun _ => True) trivial) fun x _ => hk x
  · rename_i l hs
    rw [hs] at hid
    simp only [idOk] at hid
    obtain ⟨τ, hτ, hsub⟩ : ∃ τ, locAssignTy T.data ρ l = some τ ∧ Ty.str.sub τ = true := by
      revert hid
      cases locAssignTy T.data ρ l with
      | none => simp
      | some τ => exact fun h => ⟨τ, rfl, by simpa using h⟩
    refine EMOk.bind' freshSendId_ok fun i _ => ?_
    refine EMOk.bind' (EMOk.withSendid (assign_ok ctx hτ ?_) _) fun _ _ =>
      EMOk.bind' (EMOk.pure' (Q := fun _ => True) trivial) fun x _ => hk x
    exact Ty.sub_sound τ .str _ hsub (by simp [Ty.admits])

theorem evalAtomic_ok {a : Action Native} (ha : actOk T T.data ρ a = true) :
    EMOk T ρ E (evalAtomic ctx a) fun _ => True := by
  cases a with
  | raise n =>
    simp only [actOk] at ha
    refine EMOk.modify' fun st hj => hj.enqueue ⟨fitsName_ok ha rfl, not_typeFault_type ?_⟩
    simp
  | log label expr =>
    simp only [evalAtomic]
    cases hx : expr with
    | none =>
      exact EMOk.bind' (EMOk.pure' (Q := fun _ => True) trivial) fun _ _ =>
        EMOk.modify' fun st hj => hj.emit (f := .log label _) trivial
    | some e =>
      rw [hx] at ha
      simp only [actOk, Option.all_some, exprOk] at ha
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp ha
      exact EMOk.bind' (EMOk.map' (R := fun _ => True) (evalExpr_ok ctx hτ) fun _ _ => trivial)
        fun _ _ => EMOk.modify' fun st hj => hj.emit (f := .log label _) trivial
  | assign l c =>
    simp only [actOk] at ha
    obtain ⟨τ, hτ, hc⟩ : ∃ τ, locAssignTy T.data ρ l = some τ ∧
        (contentTy T.data ρ c).any (·.fits τ) = true := by
      revert ha
      cases locAssignTy T.data ρ l with
      | none => simp
      | some τ => exact fun h => ⟨τ, rfl, by simpa using h⟩
    obtain ⟨p, hp, hf⟩ : ∃ p, contentTy T.data ρ c = some p ∧ p.fits τ = true := by
      revert hc
      cases contentTy T.data ρ c with
      | none => simp
      | some p => exact fun h => ⟨p, rfl, by simpa using h⟩
    simp only [evalAtomic]
    exact EMOk.bind' (evalContent_ok ctx hp) fun v hv => assign_ok ctx hτ (fits_admits hf hv)
  | script e =>
    simp only [actOk, exprOk] at ha
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp ha
    exact EMOk.bind' (evalExpr_ok ctx hτ) fun _ _ => EMOk.pure' trivial
  | send s => exact evalSend_ok ctx ha
  | cancel x =>
    simp only [actOk] at ha
    exact EMOk.bind' (evalLitOrExpr_ok ctx ha) fun _ _ => EMOk.modify' fun st hj => hj.emit (f := .cancel _) trivial
  | foreign _ => exact EMOk.pure' trivial
  | cond _ => exact EMOk.pure' trivial
  | foreach _ _ _ _ => exact EMOk.pure' trivial

theorem foreach_ok {arr : Expr} {item : Loc} {index : Option Loc} {body : List (Action Native)}
    (h : actOk T T.data ρ (.foreach arr item index body) = true) :
    ∃ σ, exprTy T.data ρ arr = some (.list σ) ∧ (locAssignTy T.data ρ item).any (σ.sub ·) = true ∧
      index.all (fun l => (locAssignTy T.data ρ l).any (Ty.int.sub ·)) = true ∧
      actsOk T T.data ρ body = true := by
  simp only [actOk, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h1
  · rename_i σ hσ
    simp only [Bool.and_eq_true] at h1
    exact ⟨σ, hσ, h1.1, h1.2, h2⟩
  · simp at h1

theorem foreachItems_ok {arr : Expr} {σ : Ty} (h : exprTy T.data ρ arr = some (.list σ)) :
    EMOk T ρ E (foreachItems ctx arr) fun vs => ∀ v ∈ vs, σ.admits v = true := by
  unfold foreachItems
  refine EMOk.bind' (evalExpr_ok ctx h) fun v hv => ?_
  obtain ⟨vs, rfl, hall⟩ := (admits_list_iff _ _).mp hv
  exact EMOk.pure' hall

theorem bindItem_ok {item : Loc} {index : Option Loc} {σ : Ty} {v : Value} (k : Nat)
    (hit : (locAssignTy T.data ρ item).any (σ.sub ·) = true)
    (hix : index.all (fun l => (locAssignTy T.data ρ l).any (Ty.int.sub ·)) = true)
    (hv : σ.admits v = true) : EMOk T ρ E (bindItem item index v k) fun _ => True := by
  obtain ⟨τ, hτ, hsub⟩ : ∃ τ, locAssignTy T.data ρ item = some τ ∧ σ.sub τ = true := by
    revert hit
    cases locAssignTy T.data ρ item with
    | none => simp
    | some τ => exact fun h => ⟨τ, rfl, by simpa using h⟩
  unfold bindItem
  refine EMOk.bind' (bindLoc_ok hτ (Ty.sub_sound τ σ v hsub hv)) fun _ _ => ?_
  cases hi : index with
  | none => exact EMOk.pure' trivial
  | some l =>
    rw [hi] at hix
    simp only [Option.all_some] at hix
    obtain ⟨τx, hτx, hsx⟩ : ∃ τ, locAssignTy T.data ρ l = some τ ∧ Ty.int.sub τ = true := by
      revert hix
      cases locAssignTy T.data ρ l with
      | none => simp
      | some τ => exact fun h => ⟨τ, rfl, by simpa using h⟩
    exact bindLoc_ok hτx (Ty.sub_sound τx .int _ hsx (by simp [Ty.admits]))

theorem clausesOk_cons {g : Option Expr} {body : List (Action Native)} {cs : List (Clause Native)}
    (h : clausesOk T T.data ρ (.mk g body :: cs) = true) :
    g.all (fun g => (exprTy T.data ρ g).any (·.sub .bool)) = true ∧ actsOk T T.data ρ body = true ∧
      clausesOk T T.data ρ cs = true := by
  simp only [clausesOk, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem cond_typed {g : Expr} (h : (some g).all (fun g => (exprTy T.data ρ g).any (·.sub .bool)) = true) :
    ∃ τ, exprTy T.data ρ g = some τ ∧ τ.sub .bool = true := by
  simp only [Option.all_some] at h
  revert h
  cases exprTy T.data ρ g with
  | none => simp
  | some τ => exact fun h => ⟨τ, rfl, by simpa using h⟩

mutual
theorem execA_sound {a : Action Native} {st : ExState Native} {r : ExState Native × Bool}
    (hx : Spec.ExecA ctx a st r) (ha : actOk T T.data ρ a = true) (hj : Inv T ρ E st) :
    Inv T ρ E r.1 :=
  match hx with
  | .atomic _ => runEM_ok (evalAtomic_ok ctx ha) hj
  | .cond hc => execC_sound hc (by simpa only [actOk] using ha) hj
  | .foreachError he => by
    obtain ⟨σ, hσ, -, -, -⟩ := foreach_ok ha
    have := foreachItems_ok ctx (E := E) hσ _ hj
    rw [he] at this
    exact this.1.raiseError this.2
  | .foreachOk he hf => by
    obtain ⟨σ, hσ, hit, hix, hb⟩ := foreach_ok ha
    have := foreachItems_ok ctx (E := E) hσ _ hj
    rw [he] at this
    exact execF_sound hf hit hix hb this.2 this.1
theorem execL_sound {as : List (Action Native)} {st : ExState Native} {r : ExState Native × Bool}
    (hx : Spec.ExecL ctx as st r) (ha : actsOk T T.data ρ as = true) (hj : Inv T ρ E st) :
    Inv T ρ E r.1 :=
  match hx with
  | .nil => hj
  | .consOk h1 h2 => by
    simp only [actsOk, Bool.and_eq_true] at ha
    exact execL_sound h2 ha.2 (execA_sound h1 ha.1 hj)
  | .consFail h1 => by
    simp only [actsOk, Bool.and_eq_true] at ha
    exact execA_sound h1 ha.1 hj
theorem execC_sound {cl : List (Clause Native)} {st : ExState Native} {r : ExState Native × Bool}
    (hx : Spec.ExecC ctx cl st r) (ha : clausesOk T T.data ρ cl = true) (hj : Inv T ρ E st) :
    Inv T ρ E r.1 :=
  match hx with
  | .nil => hj
  | .otherwise hl => execL_sound hl (clausesOk_cons ha).2.1 hj
  | .condError he => by
    obtain ⟨hg, -, -⟩ := clausesOk_cons ha
    obtain ⟨τ, hτ, hb⟩ := cond_typed hg
    obtain ⟨h2, h1⟩ := evalCond_sound ctx hj.store hj.eventTy hτ hb
    rw [he] at h1 h2
    simp only at h2
    exact Inv.raiseError (st := { st with store := _ }) (Inv.congr hj h2 rfl rfl) (h1 _ rfl)
  | .condTrue he hl => by
    obtain ⟨hg, hb', -⟩ := clausesOk_cons ha
    obtain ⟨τ, hτ, hb⟩ := cond_typed hg
    obtain ⟨h2, -⟩ := evalCond_sound ctx hj.store hj.eventTy hτ hb
    rw [he] at h2
    simp only at h2
    exact execL_sound hl hb' (Inv.congr hj (by simp [h2]) rfl rfl)
  | .condFalse he hc => by
    obtain ⟨hg, -, hcs⟩ := clausesOk_cons ha
    obtain ⟨τ, hτ, hb⟩ := cond_typed hg
    obtain ⟨h2, -⟩ := evalCond_sound ctx hj.store hj.eventTy hτ hb
    rw [he] at h2
    simp only at h2
    exact execC_sound hc hcs (Inv.congr hj (by simp [h2]) rfl rfl)
theorem execF_sound {item : Loc} {index : Option Loc} {body : List (Action Native)}
    {vs : List Value} {k : Nat} {st : ExState Native} {r : ExState Native × Bool} {σ : Ty}
    (hx : Spec.ExecF ctx item index body vs k st r)
    (hit : (locAssignTy T.data ρ item).any (σ.sub ·) = true)
    (hix : index.all (fun l => (locAssignTy T.data ρ l).any (Ty.int.sub ·)) = true)
    (hb : actsOk T T.data ρ body = true) (hvs : ∀ v ∈ vs, σ.admits v = true)
    (hj : Inv T ρ E st) : Inv T ρ E r.1 :=
  match hx with
  | .nil => hj
  | .bindFail (v := v) hbind => by
    have := runEM_ok (bindItem_ok k hit hix (hvs v (List.mem_cons_self ..))) hj
    rw [hbind] at this
    exact this
  | .bodyFail (v := v) hbind hl => by
    have := runEM_ok (bindItem_ok k hit hix (hvs v (List.mem_cons_self ..))) hj
    rw [hbind] at this
    exact execL_sound hl hb this
  | .bodyOk (v := v) hbind hl hf => by
    have := runEM_ok (bindItem_ok k hit hix (hvs v (List.mem_cons_self ..))) hj
    rw [hbind] at this
    exact execF_sound hf hit hix hb (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
      (execL_sound hl hb this)
end

/-- **Soundness of executable content.** A well-typed block, run from a state whose store has
its types and whose queue and effects conform, keeps all of that: every `error.execution` it
queues is benign, every event it raises or sends conforms, and `_event` does not change. -/
-- @tg: implements:: [[openspec:native-datamodel#Type Soundness]]
theorem exec_sound {b : List (Action Native)} {st : ExState Native} (hb : actsOk T T.data ρ b = true)
    (hj : Inv T ρ E st) : Inv T ρ E (execBlock ctx b st) :=
  execL_sound ctx (Spec.execActs_rel ctx b st) hb hj

end actions

/-! ## Charts -/

/-- `_event` while processing `ev`: `null` or an event, and the conforming event named `ev` when
one is being processed. -/
def EvOk (T : Sig) (ev : Option String) (E : Value) : Prop :=
  (eventTy none).admits E = true ∧
    ∀ n, ev = some n → ∃ e : Event Value, E = eventValue e ∧ e.name = n ∧ Conforms T e

/-- **A typed session**: its data items have their declared types, `_event` is `null` or an
event (the conforming event being processed, if any), its internal queue holds conforming events
only, none of them an `error.execution` caused by a type fault, and its effects conform. -/
structure SessionTyped (T : Sig) (ev : Option String) (σ : Store) (q : List (Event Value))
    (f : List (Effect Value)) : Prop where
  store : StoreOk T.data σ
  event : EvOk T ev σ.event
  queue : ∀ x ∈ q, Conforms T x
  effects : ∀ x ∈ f, EffOk T x

theorem optStr_admits (o : Option String) : (Ty.opt .str).admits ((o.map Value.str).getD .null) = true := by
  cases o <;> simp [Ty.admits, Value.isNull]

theorem eventValue_admits {ρ : Ty} (e : Event Value) (h : ρ.admits (e.data.getD .null) = true) :
    (evRec ρ).admits (eventValue e) = true :=
  admits_record_of_fields ⟨rfl, by simp [Ty.admits], rfl, by simp [Ty.admits], rfl, optStr_admits _,
    rfl, optStr_admits _, rfl, optStr_admits _, rfl, optStr_admits _, rfl, h, trivial⟩ (by rfl)

theorem eventValue_admits_none (e : Event Value) : (eventTy none).admits (eventValue e) = true := by
  simp only [eventTy, admits_opt, Bool.or_eq_true]
  exact Or.inr (eventValue_admits e (admits_any _))

/-- The type of `_event` in a transition's condition and body admits the event it matches. -/
theorem trans_event {T : Sig} {tr : Transition Native} {ev : Option String} {E : Value}
    (hm : tr.matches ev = true) (he : EvOk T ev E) :
    (eventTy (transRho T tr.events)).admits E = true := by
  cases ev with
  | none =>
    simp only [Transition.matches] at hm
    simp only [transRho, hm, ↓reduceIte]
    exact he.1
  | some n =>
    simp only [Transition.matches, List.any_eq_true] at hm
    obtain ⟨d, hd, hdm⟩ := hm
    obtain ⟨e, rfl, rfl, hc, -⟩ := he.2 n rfl
    have hne : tr.events.isEmpty = false := by
      cases h : tr.events with
      | nil => rw [h] at hd; cases hd
      | cons _ _ => rfl
    simp only [transRho, hne, Bool.false_eq_true, ↓reduceIte, eventTy]
    refine eventValue_admits e (admits_joinAll (List.mem_map_of_mem hd) ?_)
    cases hl : lookupTy d T.events with
    | none => exact admits_any _
    | some τ => exact hc (d, τ) (lookupTy_mem hl) hdm

section chart
variable {T : Sig} {c : WFChart Native}

theorem toInv (hc : ChartOk T c) {ρ : Option Ty} {ev : Option String} {st : ExState Native}
    (h : SessionTyped T ev st.store st.internal st.effects)
    (hρ : (eventTy ρ).admits st.store.event = true) : Inv T ρ st.store.event st :=
  ⟨hc.errors, hc.comm, h.store, rfl, hρ, h.queue, h.effects⟩

theorem ofInv {ρ : Option Ty} {E : Value} {ev : Option String} {st : ExState Native}
    (h : Inv T ρ E st) (he : EvOk T ev E) : SessionTyped T ev st.store st.internal st.effects :=
  ⟨h.store, h.event ▸ he, h.queue, h.effects⟩

/-- Lift a step that keeps `Inv` for every `_event` to one that keeps the session typed. -/
theorem lift (hc : ChartOk T c) {ρ : Option Ty} {ev : Option String} {st st' : ExState Native}
    (h : SessionTyped T ev st.store st.internal st.effects)
    (hρ : (eventTy ρ).admits st.store.event = true)
    (hk : Inv T ρ st.store.event st → Inv T ρ st.store.event st') :
    SessionTyped T ev st'.store st'.internal st'.effects :=
  ofInv (hk (toInv hc h hρ)) h.event

theorem declare_ok {ρ : Option Ty} {E : Value} {id : String} {v : Option Value}
    (hw : ∀ τ, lookupTy id T.data = some τ → τ.admits (v.getD .null) = true) :
    EMOk T ρ E (EM.dm (Native.declare · id v)) fun _ => True := by
  intro st hj
  rw [run_dm]
  refine ⟨hj.withStore (hj.store.setField fun τ hτ => ?_) rfl, trivial⟩
  cases hp : lookupField id st.store.params with
  | none => exact hw τ hτ
  | some w => exact hj.store.params id τ w hτ hp

theorem evalData_ok {E : Value} (ctx : Ctx) {d : DataDecl Native}
    (hd : dataOk T d = true) :
    EMOk T none E (evalData ctx d)
      fun v => ∀ τ, lookupTy d.id T.data = some τ → τ.admits (v.getD .null) = true := by
  unfold evalData
  unfold dataOk at hd
  cases hx : d.expr with
  | some e =>
    simp only [hx] at hd ⊢
    obtain ⟨π, hπ, hfit⟩ : ∃ π, exprTy T.data none e = some π ∧
        ∀ τ, lookupTy d.id T.data = some τ → π.sub τ = true := by
      revert hd
      cases lookupTy d.id T.data <;> cases exprTy T.data none e <;> simp [PTy.fits]
    exact EMOk.map' (evalExpr_ok ctx hπ) fun v hv τ hτ => Ty.sub_sound τ π v (hfit τ hτ) hv
  | none =>
    cases hc : d.content with
    | some ct =>
      simp only [hx, hc] at hd ⊢
      obtain ⟨p, hp, hfit⟩ : ∃ p, contentTy T.data none ct = some p ∧
          ∀ τ, lookupTy d.id T.data = some τ → p.fits τ = true := by
        revert hd
        cases lookupTy d.id T.data <;> cases contentTy T.data none ct <;> simp
      exact EMOk.map' (evalContent_ok ctx hp) fun v hv τ hτ => fits_admits (hfit τ hτ) hv
    | none =>
      simp only [hx, hc] at hd ⊢
      refine EMOk.pure' fun τ hτ => ?_
      rw [hτ] at hd
      exact hd

theorem evalDone_ok {E : Value} (ctx : Ctx) {id : String} {dd : Option (DoneData Native)}
    (hn : T.fitsName ("done.state." ++ id) .none = true) (hd : doneOk T id dd = true) :
    EMOk T none E (evalDone ctx dd) fun v => PayloadOk T ("done.state." ++ id) v := by
  cases dd with
  | none => exact EMOk.pure' (fitsName_ok hn rfl)
  | some dd =>
    simp only [doneOk] at hd
    obtain ⟨p, hp, hf⟩ : ∃ p, payloadTy T.data none [] dd.params dd.content = some p ∧
        T.fitsName ("done.state." ++ id) p = true := by
      revert hd
      cases payloadTy T.data none [] dd.params dd.content <;> simp
    exact EMOk.mono (evalPayload_ok ctx hp) fun v hv => fitsName_ok hf hv

theorem evalIdSpec_ok {ρ : Option Ty} {E : Value} (ctx : Ctx) {fresh : EM Native String}
    (hf : EMOk T ρ E fresh fun _ => True) {i : IdSpec Native} (hi : idOk T.data ρ i = true) :
    EMOk T ρ E (evalIdSpec ctx fresh i) fun _ => True := by
  cases i with
  | lit i => exact EMOk.pure' trivial
  | none => exact EMOk.bind' hf fun _ _ => EMOk.pure' trivial
  | loc l =>
    simp only [idOk] at hi
    obtain ⟨τ, hτ, hsub⟩ : ∃ τ, locAssignTy T.data ρ l = some τ ∧ Ty.str.sub τ = true := by
      revert hi
      cases locAssignTy T.data ρ l with
      | none => simp
      | some τ => exact fun h => ⟨τ, rfl, by simpa using h⟩
    refine EMOk.bind' hf fun i _ => EMOk.bind' (assign_ok ctx hτ ?_) fun _ _ => EMOk.pure' trivial
    exact Ty.sub_sound τ .str _ hsub (by simp [Ty.admits])

theorem evalInvoke_ok {E : Value} (ctx : Ctx) {inv : Invoke Native} (sid : String)
    (hi : invokeOk T inv = true) :
    EMOk T none E (evalInvoke ctx inv sid) fun _ => True := by
  simp only [invokeOk, Bool.and_eq_true] at hi
  obtain ⟨⟨⟨⟨⟨hty, hsrc⟩, hid⟩, hpl⟩, hct⟩, -⟩ := hi
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hpl
  unfold evalInvoke
  dsimp only
  refine EMOk.bind' (evalOpt_ok ctx hty) fun _ _ => ?_
  refine EMOk.bind' (evalOpt_ok ctx hsrc) fun _ _ => ?_
  refine EMOk.bind' (evalIdSpec_ok ctx (freshInvokeId_ok sid) hid) fun x _ => ?_
  rcases x with ⟨id, _⟩
  dsimp only
  refine EMOk.bind' (evalPayload_ok ctx hp) fun _ _ => ?_
  split
  · exact EMOk.bind' (EMOk.pure' (Q := fun _ => True) trivial) fun _ _ => EMOk.pure' trivial
  · exact EMOk.bind' (EMOk.pure' (Q := fun _ => True) trivial) fun _ _ => EMOk.pure' trivial
  · rename_i ct hne hc
    rw [hc] at hct
    cases ct with
    | markup m => exact (hne m rfl).elim
    | _ =>
      simp only at hct
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hct
      exact EMOk.bind' (EMOk.map' (R := fun _ => True) (evalContent_ok ctx hq) fun _ _ => trivial)
        fun _ _ => EMOk.pure' trivial

theorem SessionTyped.append {ev : Option String} {σ : Store} {q : List (Event Value)}
    {f : List (Effect Value)} (h : SessionTyped T ev σ q f) {x : Effect Value} (hx : EffOk T x) :
    SessionTyped T ev σ q (f ++ [x]) :=
  { h with
    effects := fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · exact h.effects y hy
      · cases hy with
        | head => exact hx
        | tail _ h' => cases h' }

/-- **The chart-level obligations.** A well-typed chart meets every obligation of
`Harel.Core.Preserves` for the typed-session invariant, admitting conforming events. -/
theorem preserves (hc : ChartOk T c) : Preserves c (SessionTyped T) (Conforms T) where
  weaken := fun _ _ _ _ h => ⟨h.store, ⟨h.event.1, fun _ hn => by cases hn⟩, h.queue, h.effects⟩
  bind := fun _ _ _ _ e h he =>
    ⟨⟨h.store.data, h.store.params, h.store.name⟩,
      ⟨eventValue_admits_none e, fun _ hn => ⟨e, rfl, Option.some.inj hn, he⟩⟩,
      h.queue, h.effects⟩
  pop := fun _ _ _ _ _ h =>
    ⟨h.queue _ (List.mem_cons_self ..),
      ⟨h.store, h.event, fun x hx => h.queue x (List.mem_cons_of_mem _ hx), h.effects⟩⟩
  forward := fun _ _ _ _ _ _ h he => h.append (x := .forward _ _) he
  uninvoke := fun _ _ _ _ _ h => h.append (x := .uninvoke _) trivial
  raiseDone := fun _ _ _ _ a h =>
    { h with
      queue := fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · exact h.queue y hy
        · cases hy with
          | head => exact ⟨fitsName_ok (hc.doneNull a) rfl, not_typeFault_name (done_name_ne _)⟩
          | tail _ h' => cases h' }
  block := fun _ ctx s b _ hb h =>
    lift hc (ρ := none) h h.event.1 fun hj => exec_sound ctx (hc.blocks s b hb) hj
  body := fun _ ctx s tr _ htr hm h => by
    have ht := hc.trans s tr htr
    simp only [transOk, Bool.and_eq_true] at ht
    exact lift hc h (trans_event hm h.event) fun hj => exec_sound ctx ht.2 hj
  cond := by
    intro ev ctx s tr g st htr hm hg h
    have ht := hc.trans s tr htr
    simp only [transOk, Bool.and_eq_true] at ht
    rw [hg] at ht
    obtain ⟨τ, hτ, hb⟩ := cond_typed ht.1
    have hρ := trans_event hm h.event
    obtain ⟨h2, h1⟩ := evalCond_sound ctx h.store hρ hτ hb
    revert h2 h1
    rcases Native.evalCond st.store ctx g with ⟨r, s'⟩
    intro h2 h1
    simp only at h2
    subst h2
    cases r with
    | ok _ => exact h
    | error e =>
      exact lift hc h hρ fun hj =>
        (Inv.congr (st' := { st with store := st.store }) hj rfl rfl rfl).raiseError (h1 e rfl)
  declare := by
    intro ev ctx s d st hd h
    have hdk := hc.data s d hd
    have := evalData_ok ctx (E := st.store.event) hdk st (toInv hc h h.event.1)
    unfold runDeclare
    split
    · rename_i hx hc'
      simp only [evalData, hx, hc', run_pure] at this
      exact ofInv (runEM_ok (declare_ok this.2) this.1) h.event
    · generalize EM.run (evalData ctx d) st = r at this ⊢
      rcases r with ⟨r, st'⟩
      cases r with
      | ok v => exact ofInv (runEM_ok (declare_ok this.2) this.1) h.event
      | error e => exact ofInv (this.1.raiseError this.2) h.event
  done := by
    intro ev ctx s p st hp h
    have := evalDone_ok ctx (E := st.store.event) (hc.doneNull p) (hc.done s p hp) st
      (toInv hc h h.event.1)
    unfold runDone
    generalize EM.run (evalDone ctx (c.state s).donedata) st = r at this ⊢
    rcases r with ⟨r, st'⟩
    cases r with
    | ok v =>
      exact ofInv (this.1.enqueue ⟨this.2, not_typeFault_name (done_name_ne _)⟩) h.event
    | error e =>
      exact ofInv ((this.1.raiseError this.2).enqueue
        ⟨fitsName_ok (hc.doneNull p) rfl, not_typeFault_name (done_name_ne _)⟩) h.event
  invoke := by
    intro ev ctx s k inv st hk h
    have hinv : inv ∈ (c.state s).invokes := List.mem_of_getElem? hk
    have := evalInvoke_ok ctx (E := st.store.event) (c.state s).id (hc.invokes s inv hinv) st
      (toInv hc h h.event.1)
    generalize EM.run (evalInvoke ctx inv (c.state s).id) st = r at this ⊢
    rcases r with ⟨r, st'⟩
    cases r with
    | ok a =>
      rcases a with ⟨_, _, _, _, _⟩
      exact ofInv (this.1.emit (f := .invoke _ _ _ _ _ _) trivial) h.event
    | error e => exact ofInv (this.1.raiseError this.2) h.event
  finish := by
    intro ev ctx s st h dd hdd
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hc.donedata s dd hdd)
    have := evalPayload_ok ctx (E := st.store.event) hp st (toInv hc h h.event.1)
    simp only [evalDone]
    generalize EM.run (evalPayload ctx [] dd.params dd.content) st = r at this ⊢
    rcases r with ⟨r, st'⟩
    cases r with
    | ok v => exact ofInv this.1 h.event
    | error e => exact ofInv (this.1.raiseError this.2) h.event

/-- The empty store of a session not started yet is typed: no item is declared yet. -/
theorem init_typed : SessionTyped T none ({} : Store) [] [] where
  store :=
    { data := fun _ _ _ _ h => by simp [lookupField] at h
      params := fun _ _ _ _ h => by simp [lookupField] at h
      name := by simp [Ty.admits, Value.isNull] }
  event := ⟨by simp [eventTy, Ty.admits, Value.isNull], fun _ h => by cases h⟩
  queue := fun _ h => by cases h
  effects := fun _ h => by cases h

/-- **Type soundness.** A macrostep of a well-typed chart, from a typed session on a conforming
external event, leaves a typed session: the store matches the declared types, the internal queue
holds only conforming events and no `error.execution` caused by a type fault, and every effect
it produced conforms to its signature. -/
-- @tg: implements:: [[openspec:native-datamodel#Type Soundness]]
-- @tg: implements:: [[openspec:native-datamodel#vertep Typed Step Hook]]
theorem macrostep_sound {v : Variant} {s s' : Snapshot Native c.n} {e : Event Value} {k : Nat}
    {effs : List (Effect Value)} (hc : ChartOk T c) (hs : SessionTyped T none s.store s.internal [])
    (he : Conforms T e) (h : Spec.MacrostepN v c s e k s' effs) :
    SessionTyped T none s'.store s'.internal effs :=
  Spec.macrostep_preserves (preserves hc) hs he h

/-- `macrostep_sound` for the interpreter: a macrostep it computes keeps the session typed. -/
theorem macrostep_sound_interp {fuel : Nat} {v : Variant} {s s' : Snapshot Native c.n}
    {e : Event Value} {effs : List (Effect Value)} (hc : ChartOk T c)
    (hs : SessionTyped T none s.store s.internal []) (he : Conforms T e)
    (h : Interp.macrostep fuel v c s e = .ok s' effs) :
    SessionTyped T none s'.store s'.internal effs :=
  Spec.macrostep_preserves_interp (preserves hc) hs he h

/-- **The store keeps its types** across a macrostep of a well-typed chart. -/
-- @tg: implements:: [[openspec:native-datamodel#Type Soundness]]
theorem store_preserved {v : Variant} {s s' : Snapshot Native c.n} {e : Event Value} {k : Nat}
    {effs : List (Effect Value)} (hc : ChartOk T c) (hs : SessionTyped T none s.store s.internal [])
    (he : Conforms T e) (h : Spec.MacrostepN v c s e k s' effs) : StoreOk T.data s'.store :=
  (macrostep_sound hc hs he h).store

/-- **Events conform** after a macrostep of a well-typed chart: every queued event and every
event sent or forwarded matches its signature, and no queued `error.execution` comes from a type
fault. -/
-- @tg: implements:: [[openspec:native-datamodel#Type Soundness]]
theorem events_conform {v : Variant} {s s' : Snapshot Native c.n} {e : Event Value} {k : Nat}
    {effs : List (Effect Value)} (hc : ChartOk T c) (hs : SessionTyped T none s.store s.internal [])
    (he : Conforms T e) (h : Spec.MacrostepN v c s e k s' effs) :
    (∀ x ∈ s'.internal, PayloadOk T x.name x.data ∧ ¬ TypeFault x) ∧ ∀ f ∈ effs, EffOk T f :=
  ⟨(macrostep_sound hc hs he h).queue, (macrostep_sound hc hs he h).effects⟩

end chart

end Harel.Native.Typing
