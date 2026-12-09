import Harel.Native.Value

/-!
# Native static types

A static type says which values a location or an expression may hold: `null`, Booleans,
integers, strings, lists of one element type, records with typed fields, `τ?` (`opt τ`, `null`
or a `τ`), `any`, which every value has and on which only equality and passing the value on are
allowed, and `never`, which no value has (the element type of `[]`). A record type constrains
the fields it lists; a field it does not list may hold anything, and a missing field reads as
`null`.

`Ty.admits τ v` decides whether `v` has type `τ`; `Ty.sub` is subtyping, proven sound
(`Ty.sub_sound`); `Ty.join` is an upper bound of two types.
-/

namespace Harel.Native

/-- A static type. -/
inductive Ty where
  | never
  | null
  | bool
  | int
  | str
  | list (τ : Ty)
  | record (fs : List (String × Ty))
  | opt (τ : Ty)
  | any
deriving Repr, Inhabited

/-- The type of the first field `k` of a record type. -/
def lookupTy (k : String) : List (String × Ty) → Option Ty
  | [] => none
  | (k', τ) :: fs => if k == k' then some τ else lookupTy k fs

/-- The type a record type gives field `k`: `any` when it does not list it. -/
def fieldTy (fs : List (String × Ty)) (k : String) : Ty := (lookupTy k fs).getD .any

def Value.isNull : Value → Bool
  | .null => true
  | _ => false

mutual
/-- Whether a value has a type. -/
def Ty.admits : Ty → Value → Bool
  | .never, _ => false
  | .null, .null => true
  | .bool, .bool _ => true
  | .int, .int _ => true
  | .str, .str _ => true
  | .list τ, .list vs => vs.all (Ty.admits τ)
  | .record fs, .record ws => Ty.admitsFields fs ws
  | .opt τ, v => v.isNull || Ty.admits τ v
  | .any, _ => true
  | _, _ => false
/-- Every listed field of a record value has its type (a missing field is `null`). -/
def Ty.admitsFields : List (String × Ty) → List (String × Value) → Bool
  | [], _ => true
  | (k, τ) :: fs, ws => Ty.admits τ ((lookupField k ws).getD .null) && Ty.admitsFields fs ws
end

mutual
/-- Subtyping: every value of the first type has the second. -/
def Ty.sub : Ty → Ty → Bool
  | _, .any => true
  | .never, _ => true
  | .null, .null => true
  | .bool, .bool => true
  | .int, .int => true
  | .str, .str => true
  | .list τ, .list σ => Ty.sub τ σ
  | .record fs, .record gs => Ty.subFields fs gs
  | .null, .opt _ => true
  | .opt τ, .opt σ => Ty.sub τ σ
  | .bool, .opt σ => Ty.sub .bool σ
  | .int, .opt σ => Ty.sub .int σ
  | .str, .opt σ => Ty.sub .str σ
  | .list τ, .opt σ => Ty.sub (.list τ) σ
  | .record fs, .opt σ => Ty.sub (.record fs) σ
  | _, _ => false
/-- Every field the second record type lists has a subtype of its type in the first. -/
def Ty.subFields (fs : List (String × Ty)) : List (String × Ty) → Bool
  | [] => true
  | (k, σ) :: gs => Ty.sub (fieldTy fs k) σ && Ty.subFields fs gs
end

/-- An upper bound of two types. -/
def Ty.join (τ σ : Ty) : Ty := if τ.sub σ then σ else if σ.sub τ then τ else .any

/-- An upper bound of a list of types (`never` for none). -/
def Ty.joinAll : List Ty → Ty
  | [] => .never
  | τ :: ts => τ.join (Ty.joinAll ts)

/-! ## Lemmas -/

theorem lookupTy_mem {k : String} : ∀ {fs : List (String × Ty)} {τ : Ty},
    lookupTy k fs = some τ → (k, τ) ∈ fs
  | [], _, h => by simp [lookupTy] at h
  | (k', τ') :: fs, τ, h => by
    unfold lookupTy at h
    split at h
    · rename_i hk
      simp only [Option.some.injEq] at h
      subst h
      simp only [beq_iff_eq] at hk
      subst hk
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookupTy_mem h)

theorem admitsFields_mem : ∀ {fs : List (String × Ty)} {ws : List (String × Value)} {k : String}
    {τ : Ty}, Ty.admitsFields fs ws = true → (k, τ) ∈ fs →
      τ.admits ((lookupField k ws).getD .null) = true
  | [], _, _, _, _, h => by simp at h
  | (k', τ') :: fs, ws, k, τ, h, hm => by
    simp only [Ty.admitsFields, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with e | e
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact h.1
    · exact admitsFields_mem h.2 e

theorem admits_fieldTy {fs : List (String × Ty)} {ws : List (String × Value)} (k : String)
    (h : Ty.admitsFields fs ws = true) : (fieldTy fs k).admits ((lookupField k ws).getD .null) = true := by
  unfold fieldTy
  cases hl : lookupTy k fs with
  | none => simp [Ty.admits]
  | some τ => exact admitsFields_mem h (lookupTy_mem hl)

theorem admits_never (v : Value) : Ty.never.admits v = false := by
  simp [Ty.admits]

theorem admits_any (v : Value) : Ty.any.admits v = true := by
  cases v <;> simp [Ty.admits]

theorem admits_opt (τ : Ty) (v : Value) : (Ty.opt τ).admits v = (v.isNull || τ.admits v) := by
  simp [Ty.admits]

theorem admits_null_iff (v : Value) : Ty.null.admits v = true ↔ v = .null := by
  cases v <;> simp [Ty.admits]

theorem admits_bool_iff (v : Value) : Ty.bool.admits v = true ↔ ∃ b, v = .bool b := by
  cases v <;> simp [Ty.admits]

theorem admits_int_iff (v : Value) : Ty.int.admits v = true ↔ ∃ i, v = .int i := by
  cases v <;> simp [Ty.admits]

theorem admits_str_iff (v : Value) : Ty.str.admits v = true ↔ ∃ s, v = .str s := by
  cases v <;> simp [Ty.admits]

theorem admits_list_iff (τ : Ty) (v : Value) :
    (Ty.list τ).admits v = true ↔ ∃ vs, v = .list vs ∧ ∀ x ∈ vs, τ.admits x = true := by
  cases v <;> simp [Ty.admits]

theorem admits_record_iff (fs : List (String × Ty)) (v : Value) :
    (Ty.record fs).admits v = true ↔ ∃ ws, v = .record ws ∧ Ty.admitsFields fs ws = true := by
  cases v <;> simp [Ty.admits]

mutual
/-- Subtyping is sound. -/
theorem Ty.sub_sound : ∀ (σ τ : Ty) (v : Value), τ.sub σ = true → τ.admits v = true → σ.admits v = true
  | .any, _, v, _, _ => admits_any v
  | .never, τ, v, hs, hv => by
    cases τ <;> simp [Ty.sub, Ty.admits] at hs hv
  | .null, τ, v, hs, hv => by
    cases τ <;> simp [Ty.sub, Ty.admits] at hs hv ⊢ <;> exact hv
  | .bool, τ, v, hs, hv => by
    cases τ <;> simp [Ty.sub, Ty.admits] at hs hv ⊢ <;> exact hv
  | .int, τ, v, hs, hv => by
    cases τ <;> simp [Ty.sub, Ty.admits] at hs hv ⊢ <;> exact hv
  | .str, τ, v, hs, hv => by
    cases τ <;> simp [Ty.sub, Ty.admits] at hs hv ⊢ <;> exact hv
  | .list σ, τ, v, hs, hv => by
    cases τ with
    | never => simp [Ty.admits] at hv
    | list τ =>
      simp only [Ty.sub] at hs
      obtain ⟨vs, rfl, hall⟩ := (admits_list_iff _ _).mp hv
      exact (admits_list_iff _ _).mpr ⟨vs, rfl, fun x hx => Ty.sub_sound σ τ x hs (hall x hx)⟩
    | _ => simp [Ty.sub] at hs
  | .record gs, τ, v, hs, hv => by
    cases τ with
    | never => simp [Ty.admits] at hv
    | record fs =>
      simp only [Ty.sub] at hs
      obtain ⟨ws, rfl, hall⟩ := (admits_record_iff _ _).mp hv
      exact (admits_record_iff _ _).mpr ⟨ws, rfl, Ty.subFields_sound gs fs ws hs hall⟩
    | _ => simp [Ty.sub] at hs
  | .opt σ, τ, v, hs, hv => by
    rw [admits_opt]
    cases τ with
    | never => simp [Ty.admits] at hv
    | null =>
      rw [(admits_null_iff v).mp hv]; simp [Value.isNull]
    | opt τ =>
      simp only [Ty.sub] at hs
      rw [admits_opt] at hv
      rcases Bool.or_eq_true_iff.mp hv with h | h
      · simp [h]
      · simp [Ty.sub_sound σ τ v hs h]
    | any => simp [Ty.sub] at hs
    | bool => simp only [Ty.sub] at hs; simp [Ty.sub_sound σ .bool v hs hv]
    | int => simp only [Ty.sub] at hs; simp [Ty.sub_sound σ .int v hs hv]
    | str => simp only [Ty.sub] at hs; simp [Ty.sub_sound σ .str v hs hv]
    | list τ => simp only [Ty.sub] at hs; simp [Ty.sub_sound σ (.list τ) v hs hv]
    | record fs => simp only [Ty.sub] at hs; simp [Ty.sub_sound σ (.record fs) v hs hv]
theorem Ty.subFields_sound : ∀ (gs fs : List (String × Ty)) (ws : List (String × Value)),
    Ty.subFields fs gs = true → Ty.admitsFields fs ws = true → Ty.admitsFields gs ws = true
  | [], _, _, _, _ => by simp [Ty.admitsFields]
  | (k, σ) :: gs, fs, ws, hs, hv => by
    simp only [Ty.subFields, Bool.and_eq_true] at hs
    simp only [Ty.admitsFields, Bool.and_eq_true]
    exact ⟨Ty.sub_sound σ _ _ hs.1 (admits_fieldTy k hv), Ty.subFields_sound gs fs ws hs.2 hv⟩
end

theorem admits_join_left {τ : Ty} (σ : Ty) {v : Value} (h : τ.admits v = true) :
    (τ.join σ).admits v = true := by
  unfold Ty.join
  split
  · exact Ty.sub_sound σ τ v (by assumption) h
  · split
    · exact h
    · exact admits_any v

theorem admits_join_right (τ : Ty) {σ : Ty} {v : Value} (h : σ.admits v = true) :
    (τ.join σ).admits v = true := by
  unfold Ty.join
  split
  · exact h
  · split
    · exact Ty.sub_sound τ σ v (by assumption) h
    · exact admits_any v

theorem admits_joinAll : ∀ {ts : List Ty} {τ : Ty} {v : Value}, τ ∈ ts → τ.admits v = true →
    (Ty.joinAll ts).admits v = true
  | [], _, _, h, _ => by simp at h
  | t :: ts, τ, v, hm, hv => by
    rcases List.mem_cons.mp hm with rfl | e
    · exact admits_join_left _ hv
    · exact admits_join_right _ (admits_joinAll e hv)

end Harel.Native
