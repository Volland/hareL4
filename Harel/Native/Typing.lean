import Harel.Native.Eval
import Harel.Native.Types

/-!
# Typing Native expressions

`infer Γ ρ e` is the static type of expression `e` in environment `Γ` (data item types) with
`_event`'s data of type `ρ` (`none` when no event is known to be bound, where `_event` is
`null` or an event). Every rule is the static mirror of one evaluator case: a well-typed
expression evaluated in a store whose data items have their types never fails with a type fault
and returns a value of its type (`eval_sound`); division by zero is still possible.
-/

namespace Harel.Native

open Harel.Core

/-- The type of `_event` for an event whose data has type `ρ`. -/
def evRec (ρ : Ty) : Ty :=
  .record [("name", .str), ("type", .str), ("sendid", .opt .str), ("origin", .opt .str),
    ("origintype", .opt .str), ("invokeid", .opt .str), ("data", ρ)]

/-- The type of `_event`: an event whose data has type `ρ`, or, when no event is known to be
bound, `null` or any event. -/
def eventTy : Option Ty → Ty
  | none => .opt (evRec .any)
  | some ρ => evRec ρ

/-- The types of the system variables. -/
def sysTy (ρ : Option Ty) : String → Option Ty
  | "_event" => some (eventTy ρ)
  | "_sessionid" => some .str
  | "_name" => some (.opt .str)
  | "_ioprocessors" => some .any
  | _ => none

/-- The type of a literal. -/
def litTy : Value → Ty
  | .null => .null
  | .bool _ => .bool
  | .int _ => .int
  | .str _ => .str
  | _ => .any

def callTy : String → List Ty → Option Ty
  | "In", [.str] => some .bool
  | "len", [.list _] => some .int
  | "len", [.str] => some .int
  | "concat", [.list τ, .list σ] => some (.list (τ.join σ))
  | "startsWith", [.str, .str] => some .bool
  | _, _ => none

def unTy : String → Ty → Option Ty
  | "!", .bool => some .bool
  | "-", .int => some .int
  | _, _ => none

def binTy : String → Ty → Ty → Option Ty
  | "+", .int, .int => some .int
  | "+", .str, .str => some .str
  | "-", .int, .int => some .int
  | "*", .int, .int => some .int
  | "/", .int, .int => some .int
  | "%", .int, .int => some .int
  | "==", _, _ => some .bool
  | "!=", _, _ => some .bool
  | "<", .int, .int => some .bool
  | "<=", .int, .int => some .bool
  | ">", .int, .int => some .bool
  | ">=", .int, .int => some .bool
  | "<", .str, .str => some .bool
  | "<=", .str, .str => some .bool
  | ">", .str, .str => some .bool
  | ">=", .str, .str => some .bool
  | "in", .str, .record _ => some .bool
  | "in", _, .list _ => some .bool
  | _, _, _ => none

/-- Whether a list of keys has no duplicates. -/
def keysNodup : List String → Bool
  | [] => true
  | k :: ks => !ks.contains k && keysNodup ks

mutual
/-- The static type of an expression, `none` when it is ill-typed. -/
def infer (Γ : List (String × Ty)) (ρ : Option Ty) : Ast → Option Ty
  | .lit v => some (litTy v)
  | .var n =>
    match sysTy ρ n with
    | some τ => some τ
    | none => lookupTy n Γ
  | .field e f =>
    match infer Γ ρ e with
    | some (.record fs) => some (fieldTy fs f)
    | _ => none
  | .index e i =>
    match infer Γ ρ e, infer Γ ρ i with
    | some (.list τ), some .int => some (.opt τ)
    | some (.record _), some .str => some .any
    | _, _ => none
  | .call f args => (inferList Γ ρ args).bind (callTy f)
  | .list es => (inferList Γ ρ es).map fun ts => .list (Ty.joinAll ts)
  | .record fs =>
    (inferFields Γ ρ fs).bind fun ts =>
      if keysNodup (fs.map (·.1)) then some (.record ts) else none
  | .un op e => (infer Γ ρ e).bind (unTy op)
  | .bin op a b =>
    (infer Γ ρ a).bind fun τ => (infer Γ ρ b).bind fun σ =>
      if op = "&&" ∨ op = "||" then
        if τ.sub .bool && σ.sub .bool then some .bool else none
      else binTy op τ σ
/-- The types of expressions, in order. -/
def inferList (Γ : List (String × Ty)) (ρ : Option Ty) : List Ast → Option (List Ty)
  | [] => some []
  | e :: es => (infer Γ ρ e).bind fun τ => (inferList Γ ρ es).map (τ :: ·)
/-- The types of record fields, in order. -/
def inferFields (Γ : List (String × Ty)) (ρ : Option Ty) :
    List (String × Ast) → Option (List (String × Ty))
  | [] => some []
  | (k, e) :: fs => (infer Γ ρ e).bind fun τ => (inferFields Γ ρ fs).map ((k, τ) :: ·)
end

/-- The type of a Native expression; an expression that does not parse has none. -/
def exprTy (Γ : List (String × Ty)) (ρ : Option Ty) (e : Expr) : Option Ty :=
  match e.ast with
  | .ok a => infer Γ ρ a
  | .error _ => none

/-! ## Stores that match their types -/

/-- A store whose declared data items and invoke parameters have their types. -/
structure StoreOk (Γ : List (String × Ty)) (s : Store) : Prop where
  data : ∀ x τ v, lookupTy x Γ = some τ → lookupField x s.data = some v → τ.admits v = true
  params : ∀ x τ v, lookupTy x Γ = some τ → lookupField x s.params = some v → τ.admits v = true
  name : (Ty.opt .str).admits s.name = true

/-- Not a type fault. -/
def Fault.IsValue : Fault → Prop
  | .type _ => False
  | _ => True

/-- An evaluation result of type `τ`: a value of the type, or a value fault. -/
def Sound (τ : Ty) : Except Fault Value → Prop
  | .ok v => τ.admits v = true
  | .error f => f.IsValue

/-- Values that have their types, pairwise. -/
def AdmitsAll : List Ty → List Value → Prop
  | [], [] => True
  | τ :: ts, v :: vs => τ.admits v = true ∧ AdmitsAll ts vs
  | _, _ => False

/-- Record fields whose values have the types, pairwise, with the same keys. -/
def AdmitsFields : List (String × Ty) → List (String × Value) → Prop
  | [], [] => True
  | (k, τ) :: ts, (k', v) :: vs => k = k' ∧ τ.admits v = true ∧ AdmitsFields ts vs
  | _, _ => False

def SoundList (ts : List Ty) : Except Fault (List Value) → Prop
  | .ok vs => AdmitsAll ts vs
  | .error f => f.IsValue

def SoundFields (ts : List (String × Ty)) : Except Fault (List (String × Value)) → Prop
  | .ok vs => AdmitsFields ts vs
  | .error f => f.IsValue

/-! ## Soundness of each evaluator case -/

theorem sysTy_none {ρ : Option Ty} {n : String} (s : Store) (h : sysTy ρ n = none) : sysVar s n = none := by
  unfold sysTy at h
  unfold sysVar
  split at h <;> simp_all

theorem sysTy_sound {ρ : Option Ty} {n : String} {τ : Ty} (s : Store)
    (he : (eventTy ρ).admits s.event = true) (hn : (Ty.opt .str).admits s.name = true)
    (h : sysTy ρ n = some τ) : ∃ v, sysVar s n = some v ∧ τ.admits v = true := by
  unfold sysTy at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact ⟨_, rfl, he⟩
  · exact ⟨_, rfl, by simp [Ty.admits]⟩
  · exact ⟨_, rfl, hn⟩
  · exact ⟨_, rfl, admits_any _⟩

theorem litTy_admits (v : Value) : (litTy v).admits v = true := by
  cases v <;> simp [litTy, Ty.admits]

theorem getField_sound {fs : List (String × Ty)} {v : Value} (f : String)
    (h : (Ty.record fs).admits v = true) : Sound (fieldTy fs f) (getField f v) := by
  obtain ⟨ws, rfl, hw⟩ := (admits_record_iff _ _).mp h
  exact admits_fieldTy f hw

theorem getIndex_list_sound {τ : Ty} {v i : Value} (hv : (Ty.list τ).admits v = true)
    (hi : Ty.int.admits i = true) : Sound (.opt τ) (getIndex v i) := by
  obtain ⟨vs, rfl, hall⟩ := (admits_list_iff _ _).mp hv
  obtain ⟨n, rfl⟩ := (admits_int_iff _).mp hi
  show (Ty.opt τ).admits (if n < 0 then .null else vs.getD n.toNat .null) = true
  rw [admits_opt]
  split
  · simp [Value.isNull]
  · rw [List.getD_eq_getElem?_getD]
    cases hx : vs[n.toNat]? with
    | none => simp [Value.isNull]
    | some x => simp [hall x (List.mem_of_getElem? hx)]

theorem getIndex_record_sound {fs : List (String × Ty)} {v i : Value}
    (hv : (Ty.record fs).admits v = true) (hi : Ty.str.admits i = true) :
    Sound .any (getIndex v i) := by
  obtain ⟨ws, rfl, -⟩ := (admits_record_iff _ _).mp hv
  obtain ⟨k, rfl⟩ := (admits_str_iff _).mp hi
  exact admits_any _

theorem callTy_sound (ctx : Ctx) {f : String} {ts : List Ty} {τ : Ty} {vs : List Value}
    (h : callTy f ts = some τ) (hv : AdmitsAll ts vs) : Sound τ (callFn ctx f vs) := by
  unfold callTy at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
  all_goals
    first
    | (match vs, hv with
       | [a], ⟨ha, _⟩ =>
         first
         | (obtain ⟨x, rfl⟩ := (admits_str_iff _).mp ha; simp [callFn, Sound, Ty.admits])
         | (obtain ⟨xs, rfl, _⟩ := (admits_list_iff _ _).mp ha; simp [callFn, Sound, Ty.admits]))
    | (match vs, hv with
       | [a, b], ⟨ha, hb, _⟩ =>
         first
         | (obtain ⟨x, rfl⟩ := (admits_str_iff _).mp ha
            obtain ⟨y, rfl⟩ := (admits_str_iff _).mp hb
            simp [callFn, Sound, Ty.admits])
         | (obtain ⟨xs, rfl, hx⟩ := (admits_list_iff _ _).mp ha
            obtain ⟨ys, rfl, hy⟩ := (admits_list_iff _ _).mp hb
            simp only [callFn, Sound]
            refine (admits_list_iff _ _).mpr ⟨_, rfl, fun z hz => ?_⟩
            rcases List.mem_append.mp hz with hz | hz
            · exact admits_join_left _ (hx z hz)
            · exact admits_join_right _ (hy z hz)))

theorem unTy_sound {op : String} {τ σ : Ty} {v : Value} (h : unTy op τ = some σ)
    (hv : τ.admits v = true) : Sound σ (unop op v) := by
  unfold unTy at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
  · obtain ⟨b, rfl⟩ := (admits_bool_iff _).mp hv; simp [unop, Sound, Ty.admits]
  · obtain ⟨i, rfl⟩ := (admits_int_iff _).mp hv; simp [unop, Sound, Ty.admits]

theorem binTy_sound {op : String} {τ σ ρ : Ty} {a b : Value} (h : binTy op τ σ = some ρ)
    (ha : τ.admits a = true) (hb : σ.admits b = true) : Sound ρ (binop op a b) := by
  unfold binTy at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
  all_goals
    first
    | (obtain ⟨x, rfl⟩ := (admits_int_iff _).mp ha
       obtain ⟨y, rfl⟩ := (admits_int_iff _).mp hb
       by_cases hy : y = 0 <;> simp [binop, hy, Sound, Fault.IsValue, Ty.admits])
    | (obtain ⟨x, rfl⟩ := (admits_str_iff _).mp ha
       obtain ⟨y, rfl⟩ := (admits_str_iff _).mp hb
       simp [binop, Sound, Ty.admits])
    | (obtain ⟨x, rfl⟩ := (admits_str_iff _).mp ha
       obtain ⟨ws, rfl, _⟩ := (admits_record_iff _ _).mp hb
       simp [binop, Sound, Ty.admits])
    | (obtain ⟨ws, rfl, _⟩ := (admits_list_iff _ _).mp hb
       cases a <;> simp [binop, Sound, Ty.admits])
    | (cases a <;> cases b <;> simp [binop, Sound, Ty.admits])

/-! ## Soundness of evaluation -/

section
variable {Γ : List (String × Ty)} {ρ : Option Ty} {s : Store} (ctx : Ctx)

theorem keysNodup_lookup : ∀ {ts : List (String × Ty)} {vs : List (String × Value)}
    {k : String} {τ : Ty}, AdmitsFields ts vs → keysNodup (ts.map (·.1)) = true → (k, τ) ∈ ts →
      τ.admits ((lookupField k vs).getD .null) = true
  | [], [], _, _, _, _, hm => by simp at hm
  | (k', τ') :: ts, (k'', v) :: vs, k, τ, hf, hn, hm => by
    obtain ⟨hkk, hv, hr⟩ := hf
    subst hkk
    simp only [List.map_cons, keysNodup, Bool.and_eq_true, Bool.not_eq_true'] at hn
    rcases List.mem_cons.mp hm with e | e
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [lookupField, hv]
    · have hk : k ≠ k' := by
        intro hk; subst hk
        have : k ∈ ts.map (·.1) := List.mem_map.mpr ⟨(k, τ), e, rfl⟩
        simp [this] at hn
      simp only [lookupField, beq_iff_eq, hk, ↓reduceIte]
      exact keysNodup_lookup hr hn.2 e
  | [], _ :: _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, h, _, _ => h.elim

theorem admits_record_of_fields {ts : List (String × Ty)} {vs : List (String × Value)}
    (h : AdmitsFields ts vs) (hn : keysNodup (ts.map (·.1)) = true) :
    (Ty.record ts).admits (.record vs) = true := by
  simp only [Ty.admits]
  suffices ∀ gs, (∀ p ∈ gs, p ∈ ts) → Ty.admitsFields gs vs = true from this ts (fun _ h => h)
  intro gs hg
  induction gs with
  | nil => simp [Ty.admitsFields]
  | cons p gs ih =>
    obtain ⟨k, τ⟩ := p
    simp only [Ty.admitsFields, Bool.and_eq_true]
    exact ⟨keysNodup_lookup h hn (hg _ (List.mem_cons_self ..)),
      ih (fun q hq => hg q (List.mem_cons_of_mem _ hq))⟩

theorem inferFields_keys : ∀ {fs : List (String × Ast)} {ts : List (String × Ty)},
    inferFields Γ ρ fs = some ts → ts.map (·.1) = fs.map (·.1)
  | [], ts, h => by simp [inferFields] at h; subst h; rfl
  | (k, e) :: fs, ts, h => by
    simp only [inferFields, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨τ, -, ts', h', rfl⟩ := h
    simp [inferFields_keys h']

theorem admitsAll_mem : ∀ {ts : List Ty} {vs : List Value} {v : Value}, AdmitsAll ts vs → v ∈ vs →
    ∃ τ ∈ ts, τ.admits v = true
  | [], [], _, _, h => by simp at h
  | τ :: ts, w :: vs, v, ⟨hw, hr⟩, hm => by
    rcases List.mem_cons.mp hm with rfl | e
    · exact ⟨τ, List.mem_cons_self .., hw⟩
    · obtain ⟨σ, hσ, h⟩ := admitsAll_mem hr e
      exact ⟨σ, List.mem_cons_of_mem _ hσ, h⟩
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim

mutual
/-- **Expression soundness.** In a store whose data items have their types and whose `_event`
has the type `ρ` gives it, a well-typed expression evaluates to a value of its type or fails with
a value fault, never a type fault. -/
-- @tg: implements:: [[openspec:native-datamodel#Type Soundness]]
theorem eval_sound (hs : StoreOk Γ s) (he : (eventTy ρ).admits s.event = true) :
    ∀ (e : Ast) (τ : Ty), infer Γ ρ e = some τ → Sound τ (eval s ctx e)
  | .lit v, τ, h => by
    simp only [infer, Option.some.injEq] at h; subst h
    exact litTy_admits v
  | .var n, τ, h => by
    simp only [infer] at h
    split at h
    · rename_i σ hσ
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨v, hv, hτ⟩ := sysTy_sound s he hs.name hσ
      simp only [eval, hv]
      exact hτ
    · rename_i hσ
      cases hv : lookupField n s.data with
      | none =>
        simp only [eval, sysTy_none s hσ, hv]
        exact trivial
      | some v =>
        simp only [eval, sysTy_none s hσ, hv]
        exact hs.data n τ v h hv
  | .field e f, τ, h => by
    simp only [infer] at h
    split at h
    · rename_i fs hfs
      simp only [Option.some.injEq] at h; subst h
      have ih := eval_sound hs he e _ hfs
      simp only [eval]
      cases hv : eval s ctx e with
      | error f' => rw [hv] at ih; exact ih
      | ok v => rw [hv] at ih; exact getField_sound f ih
    · simp at h
  | .index e i, τ, h => by
    simp only [infer] at h
    split at h
    · rename_i σ h1 h2
      simp only [Option.some.injEq] at h; subst h
      have ih1 := eval_sound hs he e _ h1
      have ih2 := eval_sound hs he i _ h2
      simp only [eval]
      cases hv : eval s ctx e with
      | error f' => rw [hv] at ih1; exact ih1
      | ok v =>
        rw [hv] at ih1
        cases hj : eval s ctx i with
        | error f' => rw [hj] at ih2; exact ih2
        | ok j => rw [hj] at ih2; exact getIndex_list_sound ih1 ih2
    · rename_i fs h1 h2
      simp only [Option.some.injEq] at h; subst h
      have ih1 := eval_sound hs he e _ h1
      have ih2 := eval_sound hs he i _ h2
      simp only [eval]
      cases hv : eval s ctx e with
      | error f' => rw [hv] at ih1; exact ih1
      | ok v =>
        rw [hv] at ih1
        cases hj : eval s ctx i with
        | error f' => rw [hj] at ih2; exact ih2
        | ok j => rw [hj] at ih2; exact getIndex_record_sound ih1 ih2
    · simp at h
  | .call f args, τ, h => by
    simp only [infer, Option.bind_eq_some_iff] at h
    obtain ⟨ts, hts, hc⟩ := h
    have ih := evalList_sound hs he args ts hts
    simp only [eval]
    cases hv : evalList s ctx args with
    | error f' => rw [hv] at ih; exact ih
    | ok vs => rw [hv] at ih; exact callTy_sound ctx hc ih
  | .list es, τ, h => by
    simp only [infer, Option.map_eq_some_iff] at h
    obtain ⟨ts, hts, rfl⟩ := h
    have ih := evalList_sound hs he es ts hts
    simp only [eval]
    cases hv : evalList s ctx es with
    | error f' => rw [hv] at ih; exact ih
    | ok vs =>
      rw [hv] at ih
      refine (admits_list_iff _ _).mpr ⟨vs, rfl, fun x hx => ?_⟩
      obtain ⟨σ, hσ, hx'⟩ := admitsAll_mem ih hx
      exact admits_joinAll hσ hx'
  | .record fs, τ, h => by
    simp only [infer, Option.bind_eq_some_iff] at h
    obtain ⟨ts, hts, hk⟩ := h
    split at hk
    · rename_i hn
      simp only [Option.some.injEq] at hk; subst hk
      have ih := evalFields_sound hs he fs ts hts
      simp only [eval]
      cases hv : evalFields s ctx fs with
      | error f' => rw [hv] at ih; exact ih
      | ok vs =>
        rw [hv] at ih
        rw [← inferFields_keys hts] at hn
        exact admits_record_of_fields ih hn
    · simp at hk
  | .un op e, τ, h => by
    simp only [infer, Option.bind_eq_some_iff] at h
    obtain ⟨σ, hσ, hu⟩ := h
    have ih := eval_sound hs he e σ hσ
    simp only [eval]
    cases hv : eval s ctx e with
    | error f' => rw [hv] at ih; exact ih
    | ok v => rw [hv] at ih; exact unTy_sound hu ih
  | .bin op a b, τ, h => by
    simp only [infer, Option.bind_eq_some_iff] at h
    obtain ⟨τa, ha, τb, hb, hop⟩ := h
    have iha := eval_sound hs he a τa ha
    have ihb := eval_sound hs he b τb hb
    by_cases hc : op = "&&" ∨ op = "||"
    · simp only [hc, ↓reduceIte] at hop
      split at hop
      · rename_i hbool
        simp only [Option.some.injEq] at hop; subst hop
        simp only [Bool.and_eq_true] at hbool
        rcases hc with rfl | rfl
        · simp only [eval]
          cases hv : eval s ctx a with
          | error f' => rw [hv] at iha; exact iha
          | ok v =>
            rw [hv] at iha
            obtain ⟨x, rfl⟩ := (admits_bool_iff _).mp (Ty.sub_sound _ _ _ hbool.1 iha)
            cases x with
            | false => simp [bind, Except.bind, Sound, Ty.admits]
            | true =>
              simp only [bind, Except.bind]
              cases hw : eval s ctx b with
              | error f' => rw [hw] at ihb; exact ihb
              | ok w =>
                rw [hw] at ihb
                obtain ⟨y, rfl⟩ := (admits_bool_iff _).mp (Ty.sub_sound _ _ _ hbool.2 ihb)
                simp [Sound, Ty.admits]
        · simp only [eval]
          cases hv : eval s ctx a with
          | error f' => rw [hv] at iha; exact iha
          | ok v =>
            rw [hv] at iha
            obtain ⟨x, rfl⟩ := (admits_bool_iff _).mp (Ty.sub_sound _ _ _ hbool.1 iha)
            cases x with
            | true => simp [bind, Except.bind, Sound, Ty.admits]
            | false =>
              simp only [bind, Except.bind]
              cases hw : eval s ctx b with
              | error f' => rw [hw] at ihb; exact ihb
              | ok w =>
                rw [hw] at ihb
                obtain ⟨y, rfl⟩ := (admits_bool_iff _).mp (Ty.sub_sound _ _ _ hbool.2 ihb)
                simp [Sound, Ty.admits]
      · simp at hop
    · simp only [hc, ↓reduceIte] at hop
      have h1 : op ≠ "&&" := fun e => hc (Or.inl e)
      have h2 : op ≠ "||" := fun e => hc (Or.inr e)
      rw [eval.eq_11 s ctx op a b h1 h2]
      cases hv : eval s ctx a with
      | error f' => rw [hv] at iha; exact iha
      | ok v =>
        rw [hv] at iha
        cases hw : eval s ctx b with
        | error f' => rw [hw] at ihb; exact ihb
        | ok w => rw [hw] at ihb; exact binTy_sound hop iha ihb
theorem evalList_sound (hs : StoreOk Γ s) (he : (eventTy ρ).admits s.event = true) :
    ∀ (es : List Ast) (ts : List Ty), inferList Γ ρ es = some ts → SoundList ts (evalList s ctx es)
  | [], ts, h => by
    simp only [inferList, Option.some.injEq] at h; subst h
    simp [evalList, SoundList, AdmitsAll]
  | e :: es, ts, h => by
    simp only [inferList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨τ, hτ, ts', hts', rfl⟩ := h
    have ih1 := eval_sound hs he e τ hτ
    have ih2 := evalList_sound hs he es ts' hts'
    simp only [evalList]
    cases hv : eval s ctx e with
    | error f' => rw [hv] at ih1; exact ih1
    | ok v =>
      rw [hv] at ih1
      cases hw : evalList s ctx es with
      | error f' => rw [hw] at ih2; exact ih2
      | ok vs => rw [hw] at ih2; exact ⟨ih1, ih2⟩
theorem evalFields_sound (hs : StoreOk Γ s) (he : (eventTy ρ).admits s.event = true) :
    ∀ (fs : List (String × Ast)) (ts : List (String × Ty)), inferFields Γ ρ fs = some ts →
      SoundFields ts (evalFields s ctx fs)
  | [], ts, h => by
    simp only [inferFields, Option.some.injEq] at h; subst h
    simp [evalFields, SoundFields, AdmitsFields]
  | (k, e) :: fs, ts, h => by
    simp only [inferFields, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨τ, hτ, ts', hts', rfl⟩ := h
    have ih1 := eval_sound hs he e τ hτ
    have ih2 := evalFields_sound hs he fs ts' hts'
    simp only [evalFields]
    cases hv : eval s ctx e with
    | error f' => rw [hv] at ih1; exact ih1
    | ok v =>
      rw [hv] at ih1
      cases hw : evalFields s ctx fs with
      | error f' => rw [hw] at ih2; exact ih2
      | ok vs => rw [hw] at ih2; exact ⟨rfl, ih1, ih2⟩
end

end

/-! ## Locations -/

/-- The type of the only field `f` of a record type; `none` when it lists `f` once or more. -/
def uniqueField (fs : List (String × Ty)) (f : String) : Option Ty :=
  match fs.filter (·.1 == f) with
  | [(_, τ)] => some τ
  | _ => none

/-- Whether an index expression is an integer. -/
def intIndex (Γ : List (String × Ty)) (ρ : Option Ty) (i : Ast) : Bool :=
  (infer Γ ρ i).any (·.sub .int)

/-- The type a value assigned through `steps` must have, inside a value of type `τ`: through
the only field of a record type, a constant string key of one, or an integer index of a list
type. -/
def stepsTy (Γ : List (String × Ty)) (ρ : Option Ty) : Ty → List Step → Option Ty
  | τ, [] => some τ
  | .record fs, .field f :: rest => (uniqueField fs f).bind (stepsTy Γ ρ · rest)
  | .record fs, .index (.lit (.str k)) :: rest => (uniqueField fs k).bind (stepsTy Γ ρ · rest)
  | .list τ, .index i :: rest => if intIndex Γ ρ i then stepsTy Γ ρ τ rest else none
  | _, _ => none

/-- The type a value assigned to a location must have: the location is a declared data item,
not a system variable, followed by steps. -/
def assignTy (Γ : List (String × Ty)) (ρ : Option Ty) (p : Path) : Option Ty :=
  if (sysTy ρ p.base).isSome then none else (lookupTy p.base Γ).bind (stepsTy Γ ρ · p.steps)

/-- The type of the value read through `steps` from a value of type `τ`, as the expression
rules type field access and indexing. -/
def readStepsTy (Γ : List (String × Ty)) (ρ : Option Ty) : Ty → List Step → Option Ty
  | τ, [] => some τ
  | .record fs, .field f :: rest => readStepsTy Γ ρ (fieldTy fs f) rest
  | .list τ, .index i :: rest =>
    if (infer Γ ρ i).any (·.sub .int) then readStepsTy Γ ρ (.opt τ) rest else none
  | .record _, .index i :: rest =>
    if (infer Γ ρ i).any (·.sub .str) then readStepsTy Γ ρ .any rest else none
  | _, _ => none

/-- The type of the value a location reads. -/
def readTy (Γ : List (String × Ty)) (ρ : Option Ty) (p : Path) : Option Ty :=
  (infer Γ ρ (.var p.base)).bind (readStepsTy Γ ρ · p.steps)

/-- The type a location requires of assigned values; a location that does not parse has none. -/
def locAssignTy (Γ : List (String × Ty)) (ρ : Option Ty) (l : Loc) : Option Ty :=
  match l.path with
  | .ok p => assignTy Γ ρ p
  | .error _ => none

/-- The type of the value a location reads; a location that does not parse has none. -/
def locReadTy (Γ : List (String × Ty)) (ρ : Option Ty) (l : Loc) : Option Ty :=
  match l.path with
  | .ok p => readTy Γ ρ p
  | .error _ => none

theorem lookupField_setField_self (k : String) (v : Value) :
    ∀ fs : List (String × Value), lookupField k (setField k v fs) = some v
  | [] => by simp [setField, lookupField]
  | (k', w) :: fs => by
    unfold setField
    split
    · simp [lookupField]
    · rename_i h
      simp only [lookupField, h, Bool.false_eq_true, ↓reduceIte]
      exact lookupField_setField_self k v fs

theorem lookupField_setField_ne {k j : String} (v : Value) (h : j ≠ k) :
    ∀ fs : List (String × Value), lookupField j (setField k v fs) = lookupField j fs
  | [] => by simp [setField, lookupField, beq_iff_eq, h]
  | (k', w) :: fs => by
    unfold setField
    split
    · rename_i hk
      simp only [beq_iff_eq] at hk
      subst hk
      simp [lookupField, h]
    · simp only [lookupField]
      split
      · rfl
      · exact lookupField_setField_ne v h fs

theorem admitsFields_iff : ∀ (fs : List (String × Ty)) (ws : List (String × Value)),
    Ty.admitsFields fs ws = true ↔ ∀ p ∈ fs, p.2.admits ((lookupField p.1 ws).getD .null) = true
  | [], _ => by simp [Ty.admitsFields]
  | (k, τ) :: fs, ws => by
    simp [Ty.admitsFields, admitsFields_iff fs ws]

theorem uniqueField_spec {fs : List (String × Ty)} {f : String} {τ : Ty}
    (h : uniqueField fs f = some τ) : (f, τ) ∈ fs ∧ ∀ p ∈ fs, p.1 = f → p.2 = τ := by
  unfold uniqueField at h
  split at h
  · rename_i k τ' hf
    simp only [Option.some.injEq] at h
    subst h
    have hm : (k, τ') ∈ fs.filter (·.1 == f) := by rw [hf]; exact List.mem_singleton_self _
    have hk : k = f := by simpa using (List.mem_filter.mp hm).2
    subst hk
    refine ⟨(List.mem_filter.mp hm).1, fun p hp hpf => ?_⟩
    have : p ∈ fs.filter (·.1 == k) := List.mem_filter.mpr ⟨hp, by simpa using hpf⟩
    rw [hf] at this
    simp only [List.mem_singleton] at this
    rw [this]
  · simp at h

/-- Setting the only field `f` of a record to a value of its type keeps the record's type. -/
theorem admits_setField {fs : List (String × Ty)} {ws : List (String × Value)} {f : String}
    {τ : Ty} {w : Value} (hu : uniqueField fs f = some τ) (hr : Ty.admitsFields fs ws = true)
    (hw : τ.admits w = true) : Ty.admitsFields fs (setField f w ws) = true := by
  rw [admitsFields_iff] at hr ⊢
  intro p hp
  by_cases hk : p.1 = f
  · rw [hk, lookupField_setField_self]
    rw [(uniqueField_spec hu).2 p hp hk]
    exact hw
  · rw [lookupField_setField_ne w hk]
    exact hr p hp

theorem mem_set_of {α : Type} {l : List α} {n : Nat} {a x : α} (h : x ∈ l.set n a) : x ∈ l ∨ x = a := by
  induction l generalizing n with
  | nil => simp at h
  | cons y l ih =>
    cases n with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (List.mem_cons_of_mem _ h)
    | succ n =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih h with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

section
variable {Γ : List (String × Ty)} {ρ : Option Ty} {s : Store} (ctx : Ctx)

/-- Assigning a value of the required type through well-typed steps keeps the outer value's type,
or fails with a value fault (an index out of range). -/
theorem setPath_sound (hs : StoreOk Γ s) (he : (eventTy ρ).admits s.event = true) :
    ∀ (steps : List Step) (τ σ : Ty) (v w : Value), stepsTy Γ ρ τ steps = some σ →
      τ.admits v = true → σ.admits w = true → Sound τ (setPath s ctx v steps w)
  | [], τ, σ, v, w, h, _, hw => by
    simp only [stepsTy, Option.some.injEq] at h; subst h
    simpa [setPath, Sound] using hw
  | .field f :: rest, τ, σ, v, w, h, hv, hw => by
    cases τ with
    | record fs =>
      simp only [stepsTy, Option.bind_eq_some_iff] at h
      obtain ⟨τf, hu, hrest⟩ := h
      obtain ⟨ws, rfl, hws⟩ := (admits_record_iff _ _).mp hv
      have hin : τf.admits ((lookupField f ws).getD .null) = true :=
        admitsFields_mem hws (uniqueField_spec hu).1
      have ih := setPath_sound hs he rest τf σ _ w hrest hin hw
      simp only [setPath]
      cases hr : setPath s ctx ((lookupField f ws).getD .null) rest w with
      | error f' => rw [hr] at ih; exact ih
      | ok u =>
        rw [hr] at ih
        exact (admits_record_iff _ _).mpr ⟨_, rfl, admits_setField hu hws ih⟩
    | _ => simp [stepsTy] at h
  | .index i :: rest, τ, σ, v, w, h, hv, hw => by
    cases τ with
    | record fs =>
      match i, h with
      | .lit (.str k), h =>
        simp only [stepsTy, Option.bind_eq_some_iff] at h
        obtain ⟨τf, hu, hrest⟩ := h
        obtain ⟨ws, rfl, hws⟩ := (admits_record_iff _ _).mp hv
        have hin : τf.admits ((lookupField k ws).getD .null) = true :=
          admitsFields_mem hws (uniqueField_spec hu).1
        have ih := setPath_sound hs he rest τf σ _ w hrest hin hw
        simp only [setPath, eval, bind, Except.bind]
        cases hr : setPath s ctx ((lookupField k ws).getD .null) rest w with
        | error f' => rw [hr] at ih; exact ih
        | ok u =>
          rw [hr] at ih
          exact (admits_record_iff _ _).mpr ⟨_, rfl, admits_setField hu hws ih⟩
      | .lit .null, h | .lit (.bool _), h | .lit (.int _), h | .lit (.list _), h
      | .lit (.record _), h | .var _, h | .field _ _, h | .index _ _, h | .call _ _, h
      | .list _, h | .record _, h | .un _ _, h | .bin _ _ _, h => simp [stepsTy] at h
    | list τ =>
      simp only [stepsTy] at h
      split at h
      · rename_i hi
        obtain ⟨vs, rfl, hall⟩ := (admits_list_iff _ _).mp hv
        obtain ⟨ti, hti, hsub⟩ : ∃ ti, infer Γ ρ i = some ti ∧ ti.sub .int = true := by
          unfold intIndex at hi
          cases hx : infer Γ ρ i with
          | none => simp [hx] at hi
          | some ti => exact ⟨ti, rfl, by simpa [hx] using hi⟩
        have hie := eval_sound ctx hs he i _ hti
        simp only [setPath, bind, Except.bind]
        cases hiv : eval s ctx i with
        | error f' => rw [hiv] at hie; exact hie
        | ok iv =>
          rw [hiv] at hie
          obtain ⟨n, rfl⟩ := (admits_int_iff _).mp (Ty.sub_sound _ _ _ hsub hie)
          simp only
          split
          · rename_i hn
            have hin : τ.admits (vs.getD n.toNat .null) = true := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn.2]
              exact hall _ (List.getElem_mem _)
            have ih := setPath_sound hs he rest τ σ _ w h hin hw
            cases hr : setPath s ctx (vs.getD n.toNat .null) rest w with
            | error f' => rw [hr] at ih; exact ih
            | ok u =>
              rw [hr] at ih
              refine (admits_list_iff _ _).mpr ⟨_, rfl, fun x hx => ?_⟩
              rcases mem_set_of hx with hx | rfl
              · exact hall x hx
              · exact ih
          · simp [throw, throwThe, MonadExceptOf.throw, Sound, Fault.IsValue]
      · simp at h
    | _ => simp [stepsTy] at h

/-- Reading through well-typed steps gives a value of the read type, or a value fault. -/
theorem readSteps_sound (hs : StoreOk Γ s) (he : (eventTy ρ).admits s.event = true) :
    ∀ (steps : List Step) (τ σ : Ty) (v : Value), readStepsTy Γ ρ τ steps = some σ →
      τ.admits v = true →
      Sound σ (steps.foldlM (init := v) fun v st =>
        match st with
        | .field f => getField f v
        | .index i => do getIndex v (← eval s ctx i))
  | [], τ, σ, v, h, hv => by
    simp only [readStepsTy, Option.some.injEq] at h; subst h
    simpa [Sound, pure, Except.pure] using hv
  | .field f :: rest, τ, σ, v, h, hv => by
    cases τ with
    | record fs =>
      simp only [readStepsTy] at h
      have h1 := getField_sound f hv
      simp only [List.foldlM_cons, bind, Except.bind]
      cases hg : getField f v with
      | error f' => rw [hg] at h1; exact h1
      | ok u => rw [hg] at h1; exact readSteps_sound hs he rest _ σ u h h1
    | _ => simp [readStepsTy] at h
  | .index i :: rest, τ, σ, v, h, hv => by
    cases τ with
    | list τ =>
      simp only [readStepsTy] at h
      split at h
      · rename_i hi
        obtain ⟨ti, hti, hsub⟩ : ∃ ti, infer Γ ρ i = some ti ∧ ti.sub .int = true := by
          cases hx : infer Γ ρ i with
          | none => simp [hx] at hi
          | some ti => exact ⟨ti, rfl, by simpa [hx] using hi⟩
        have hie := eval_sound ctx hs he i _ hti
        simp only [List.foldlM_cons, bind, Except.bind]
        cases hiv : eval s ctx i with
        | error f' => rw [hiv] at hie; exact hie
        | ok iv =>
          rw [hiv] at hie
          have h1 := getIndex_list_sound hv (Ty.sub_sound _ _ _ hsub hie)
          simp only
          cases hg : getIndex v iv with
          | error f' => rw [hg] at h1; exact h1
          | ok u => rw [hg] at h1; exact readSteps_sound hs he rest _ σ u h h1
      · simp at h
    | record fs =>
      simp only [readStepsTy] at h
      split at h
      · rename_i hi
        obtain ⟨ti, hti, hsub⟩ : ∃ ti, infer Γ ρ i = some ti ∧ ti.sub .str = true := by
          cases hx : infer Γ ρ i with
          | none => simp [hx] at hi
          | some ti => exact ⟨ti, rfl, by simpa [hx] using hi⟩
        have hie := eval_sound ctx hs he i _ hti
        simp only [List.foldlM_cons, bind, Except.bind]
        cases hiv : eval s ctx i with
        | error f' => rw [hiv] at hie; exact hie
        | ok iv =>
          rw [hiv] at hie
          have h1 := getIndex_record_sound hv (Ty.sub_sound _ _ _ hsub hie)
          simp only
          cases hg : getIndex v iv with
          | error f' => rw [hg] at h1; exact h1
          | ok u => rw [hg] at h1; exact readSteps_sound hs he rest _ σ u h h1
      · simp at h
    | _ => simp [readStepsTy] at h

theorem readPath_sound (hs : StoreOk Γ s) (he : (eventTy ρ).admits s.event = true) {p : Path}
    {σ : Ty} (h : readTy Γ ρ p = some σ) : Sound σ (readPath s ctx p) := by
  simp only [readTy, Option.bind_eq_some_iff] at h
  obtain ⟨τ, hτ, hst⟩ := h
  have h0 := eval_sound ctx hs he (.var p.base) τ hτ
  simp only [readPath, bind, Except.bind]
  cases hv : eval s ctx (.var p.base) with
  | error f' => rw [hv] at h0; exact h0
  | ok v => rw [hv] at h0; exact readSteps_sound ctx hs he p.steps τ σ v hst h0

/-- Assigning a value of the required type to a well-typed location keeps the store typed, or
fails with a value fault; the event and the parameters do not change. -/
theorem assignPath_sound (hs : StoreOk Γ s) (he : (eventTy ρ).admits s.event = true) {p : Path}
    {σ : Ty} {w : Value} (h : assignTy Γ ρ p = some σ) (hw : σ.admits w = true) :
    match assignPath s ctx p w with
    | .ok s' => StoreOk Γ s' ∧ s'.event = s.event ∧ s'.params = s.params ∧ s'.name = s.name
    | .error f => f.IsValue := by
  unfold assignTy at h
  split at h
  · simp at h
  · rename_i hsys
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨τ, hτ, hst⟩ := h
    have hsys' : sysVar s p.base = none := sysTy_none s (by simpa using hsys)
    cases hv : lookupField p.base s.data with
    | none =>
      simp only [assignPath, hsys', Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hv]
      exact trivial
    | some v =>
      have hvτ := hs.data p.base τ v hτ hv
      have hsp := setPath_sound ctx hs he p.steps τ σ v w hst hvτ hw
      simp only [assignPath, hsys', Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hv,
        bind, Except.bind, pure, Except.pure]
      cases hr : setPath s ctx v p.steps w with
      | error f' => rw [hr] at hsp; exact hsp
      | ok u =>
        rw [hr] at hsp
        refine ⟨⟨fun x τx vx hx hvx => ?_, hs.params, hs.name⟩, rfl, rfl, rfl⟩
        by_cases hxb : x = p.base
        · subst hxb
          rw [hτ] at hx
          simp only [Option.some.injEq] at hx
          subst hx
          rw [lookupField_setField_self] at hvx
          simp only [Option.some.injEq] at hvx
          exact hvx ▸ hsp
        · rw [lookupField_setField_ne _ hxb] at hvx
          exact hs.data x τx vx hx hvx

end

end Harel.Native
