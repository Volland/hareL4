import Harel.Scxml.Parse
import Harel.Xml.RoundTrip

/-!
# Round trip

For every chart that can be written as SCXML (`Exportable`: its strings are XML text, its token
lists are tokens, its extensions are well-formed foreign XML in canonical order), the exported
tree is `WFXml` (`print_wfXml`), importing it returns the chart (`elab_print`), and so does
parsing its text (`parse_print`).
-/

namespace Harel.Scxml

open Harel.Core
open Harel.Xml (XmlTree Attr)

/-! ## Tokens -/

theorem tokensAux_word (w : List Char) (cs r : List Char) (hcs : ∀ c ∈ cs, Harel.Xml.isWs c = false) :
    tokensAux (cs ++ r) w = tokensAux r (w ++ cs) := by
  induction cs generalizing w with
  | nil => simp
  | cons c cs ih =>
    have hc := hcs c (by simp)
    simp only [List.cons_append, tokensAux, hc, Bool.false_eq_true, ite_false]
    rw [ih _ (fun d hd => hcs d (by simp [hd]))]
    simp

theorem tokens_unwords (ws : List String) (h : ∀ w ∈ ws, isToken w = true) :
    tokens (unwords ws) = ws := by
  have key : ∀ ws : List String, (∀ w ∈ ws, isToken w = true) →
      tokensAux (unwords ws).toList [] = ws := by
    intro ws h
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      have hw := h w (by simp)
      simp only [isToken, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hw
      have hne : w.toList ≠ [] := by
        intro he; simp [String.toList_eq_nil_iff.1 he] at hw
      have hws : ∀ c ∈ w.toList, Harel.Xml.isWs c = false := fun c hc => by
        exact (hw.2 c hc).2
      cases ws with
      | nil =>
        simp only [unwords]
        rw [← List.append_nil w.toList, tokensAux_word _ _ _ hws]
        simp [tokensAux, hne, String.ofList_toList]
      | cons v vs =>
        simp only [unwords, String.toList_append]
        rw [List.append_assoc, tokensAux_word _ _ _ hws]
        have hsp : Harel.Xml.isWs ' ' = true := by decide
        rw [show (" " : String).toList = [' '] from rfl, List.singleton_append]
        simp only [List.nil_append, tokensAux, hsp, ite_true, List.isEmpty_iff, hne, ite_false,
          String.ofList_toList]
        rw [ih (fun x hx => h x (by simp [hx]))]
  exact key ws h

/-! ## Extension fragments -/

mutual
theorem ofXml_toXml : (n : XNode) → ofXml (toXml n) = n
  | .elem ns name attrs kids => by
    simp only [toXml, ofXml, List.map_map, ofXmlList_toXmlList kids]
    congr 1
    conv => rhs; rw [← List.map_id attrs]
    exact List.map_congr_left (fun a _ => rfl)
  | .text s => rfl
theorem ofXmlList_toXmlList : (ns : List XNode) → ofXmlList (toXmlList ns) = ns
  | [] => rfl
  | n :: ns => by simp only [toXmlList, ofXmlList, ofXml_toXml n, ofXmlList_toXmlList ns]
end

/-! ## Children -/

/-- An element in the SCXML namespace. -/
def IsScx (t : XmlTree) : Prop := ∃ name attrs kids, t = .elem scxmlNs name attrs kids

/-- An element in another namespace. -/
def IsForeign (t : XmlTree) : Prop := ∃ ns name attrs kids, t = .elem ns name attrs kids ∧ ns ≠ scxmlNs

theorem indexed_fst (m : Nat) (ks : List XmlTree) : (indexed m ks).map Prod.fst = ks := by
  induction ks generalizing m with
  | nil => rfl
  | cons k ks ih => simp [indexed, ih]

theorem indexed_append (m : Nat) (A B : List XmlTree) :
    indexed m (A ++ B) = indexed m A ++ indexed (m + countList A) B := by
  induction A generalizing m with
  | nil => simp [indexed, countList]
  | cons a A ih => simp [indexed, ih, countList, Nat.add_assoc]

theorem splitKids_foreign (F : List (Nat × XmlTree)) (Y : List XmlTree) (j m : Nat)
    (hF : ∀ x ∈ F, x.1 = j ∧ IsForeign x.2) :
    splitKids j (indexed m (F.map Prod.snd ++ Y)) =
      let r := splitKids j (indexed (m + countList (F.map Prod.snd)) Y); (r.1, r.2.1, F ++ r.2.2) := by
  induction F generalizing m with
  | nil => simp [countList]
  | cons x F ih =>
    obtain ⟨hj, ns, name, attrs, kids, hx, hns⟩ := hF x (by simp)
    obtain ⟨p, t⟩ := x
    simp only at hj hx; subst hj hx
    simp only [List.map_cons, List.cons_append, indexed, splitKids, beq_iff_eq, hns, ite_false]
    rw [ih _ (fun y hy => hF y (by simp [hy]))]
    simp [countList, Nat.add_assoc]

theorem takeWhile_all {α : Type} (p : α → Bool) (X : List α) (h : ∀ x ∈ X, p x = true) :
    X.takeWhile p = X := by
  induction X with
  | nil => rfl
  | cons y ys ih => simp [h y (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem dropWhile_all {α : Type} (p : α → Bool) (X : List α) (h : ∀ x ∈ X, p x = true) :
    X.dropWhile p = [] := by
  induction X with
  | nil => rfl
  | cons y ys ih => simp [h y (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem mem_takeWhile {α : Type} {p : α → Bool} {X : List α} {x : α} (h : x ∈ X.takeWhile p) :
    x ∈ X ∧ p x = true := by
  induction X with
  | nil => simp at h
  | cons y ys ih =>
    by_cases hy : p y = true
    · simp only [List.takeWhile_cons, hy, ite_true, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨by simp, hy⟩
      · exact ⟨by simp [(ih h).1], (ih h).2⟩
    · simp [hy] at h

theorem dropWhile_gt (X : List (Nat × XmlTree)) (j : Nat) (hs : X.Pairwise (fun a b => a.1 ≤ b.1)) :
    ∀ x ∈ X.dropWhile (·.1 ≤ j), j < x.1 := by
  induction X with
  | nil => simp
  | cons y ys ih =>
    rw [List.pairwise_cons] at hs
    by_cases hy : y.1 ≤ j
    · simp only [List.dropWhile_cons, hy, decide_true, ite_true]; exact ih hs.2
    · simp only [List.dropWhile_cons, hy, decide_false, Bool.false_eq_true, ite_false, List.mem_cons]
      rintro x (rfl | hx)
      · omega
      · have := hs.1 x hx; omega

theorem dropWhile_sorted (X : List (Nat × XmlTree)) (j : Nat) (hs : X.Pairwise (fun a b => a.1 ≤ b.1)) :
    (X.dropWhile (·.1 ≤ j)).Pairwise (fun a b => a.1 ≤ b.1) :=
  hs.sublist (List.dropWhile_suffix _).sublist

theorem splitKids_weave (K : List XmlTree) (X : List (Nat × XmlTree)) (j m : Nat)
    (hK : ∀ k ∈ K, IsScx k) (hX : ∀ x ∈ X, IsForeign x.2) (hlo : ∀ x ∈ X, j ≤ x.1)
    (hhi : ∀ x ∈ X, x.1 ≤ j + K.length) (hs : X.Pairwise (fun a b => a.1 ≤ b.1)) :
    (splitKids j (indexed m (weave j K X))).1.map Prod.fst = K ∧
      (splitKids j (indexed m (weave j K X))).2.1 = "" ∧
      (splitKids j (indexed m (weave j K X))).2.2 = X := by
  induction K generalizing j m X with
  | nil =>
    have hall : ∀ x ∈ X, x.1 = j := fun x hx => by have := hlo x hx; have := hhi x hx; simp at this; omega
    have hd : X.dropWhile (·.1 ≤ j) = [] := dropWhile_all _ X (fun x hx => by simp [hall x hx])
    have ht : X.takeWhile (·.1 ≤ j) = X := takeWhile_all _ X (fun x hx => by simp [hall x hx])
    rw [weave]; simp only [hd, ht, List.map_nil, List.append_nil]
    rw [← List.append_nil (X.map Prod.snd), splitKids_foreign _ _ _ _
      (fun x hx => ⟨hall x hx, hX x hx⟩)]
    simp [indexed, splitKids]
  | cons k K ih =>
    obtain ⟨name, attrs, kids, rfl⟩ := hK k (by simp)
    have hnow : ∀ x ∈ X.takeWhile (·.1 ≤ j), x.1 = j ∧ IsForeign x.2 := fun x hx => by
      obtain ⟨hm, this⟩ := mem_takeWhile hx
      simp only [decide_eq_true_eq] at this
      exact ⟨by have := hlo x hm; omega, hX x hm⟩
    have hlater := dropWhile_gt X j hs
    have hsub : ∀ x ∈ X.dropWhile (·.1 ≤ j), x ∈ X := fun x hx => (List.dropWhile_suffix _).subset hx
    obtain ⟨h1, h2, h3⟩ := ih (X.dropWhile (·.1 ≤ j)) (j + 1)
      (m + countList ((X.takeWhile (·.1 ≤ j)).map Prod.snd) + count (.elem scxmlNs name attrs kids))
      (fun k hk => hK k (by simp [hk])) (fun x hx => hX x (hsub x hx))
      (fun x hx => hlater x hx)
      (fun x hx => by have := hhi x (hsub x hx); simp at this; omega)
      (dropWhile_sorted X j hs)
    rw [weave]
    rw [splitKids_foreign _ _ _ _ hnow]
    simp only [indexed, splitKids, beq_self_eq_true, ite_true, List.map_cons]
    refine ⟨by rw [h1], h2, ?_⟩
    rw [h3, List.takeWhile_append_dropWhile]

/-! ## Extensions -/

/-- A foreign attribute extension that can be written. -/
def AttrExt (x : Extension) : Prop :=
  ∃ v, x.value = .attr v ∧ x.position = 0 ∧ x.ns ≠ "" ∧ x.ns ≠ harelNs ∧
    Harel.Xml.attrOk ⟨x.ns, x.name, v⟩ = true

/-- A foreign element extension at a position at most `n`. -/
def ElemExt (n : Nat) (x : Extension) : Prop :=
  ∃ attrs kids, x.value = .elem (.elem x.ns x.name attrs kids) ∧ x.ns ≠ scxmlNs ∧ x.position ≤ n ∧
    Harel.Xml.WFNode (toXml (.elem x.ns x.name attrs kids))

/-- Extensions in canonical order: foreign attributes with distinct names, then foreign elements
by position, each at most `n`. -/
def ExtsOk (n : Nat) (xs : List Extension) : Prop :=
  ∃ as es, xs = as ++ es ∧ (∀ x ∈ as, AttrExt x) ∧ (∀ x ∈ es, ElemExt n x) ∧
    es.Pairwise (fun a b => a.position ≤ b.position) ∧ (Harel.Xml.attrKeys (extAttrs as)).Nodup

theorem extAttrs_append (as es : List Extension) : extAttrs (as ++ es) = extAttrs as ++ extAttrs es := by
  simp [extAttrs, List.filterMap_append]

theorem extElems_append (as es : List Extension) : extElems (as ++ es) = extElems as ++ extElems es := by
  simp [extElems, List.filterMap_append]

theorem extAttrs_elems {n : Nat} (es : List Extension) (h : ∀ x ∈ es, ElemExt n x) : extAttrs es = [] := by
  induction es with
  | nil => rfl
  | cons x es ih =>
    obtain ⟨attrs, kids, hv, -⟩ := h x (by simp)
    simp [extAttrs, hv] at ih ⊢
    exact ih (fun y hy => h y (by simp [hy]))

theorem extElems_attrs (as : List Extension) (h : ∀ x ∈ as, AttrExt x) : extElems as = [] := by
  induction as with
  | nil => rfl
  | cons x as ih =>
    obtain ⟨v, hv, -⟩ := h x (by simp)
    simp [extElems, hv] at ih ⊢
    exact ih (fun y hy => h y (by simp [hy]))

theorem extElems_eq {n : Nat} (es : List Extension) (h : ∀ x ∈ es, ElemExt n x) :
    extElems es = es.map fun x => (x.position, toXml (match x.value with
      | .elem t => t | .attr _ => .text "")) := by
  induction es with
  | nil => rfl
  | cons x es ih =>
    obtain ⟨attrs, kids, hv, -⟩ := h x (by simp)
    simp [extElems, hv] at ih ⊢
    exact ih (fun y hy => h y (by simp [hy]))

/-- No-namespace attributes as name-value pairs. -/
def pairs (A : List Attr) : List (String × String) := A.map fun a => (a.name, a.value)

theorem splitAttrs_append (A B : List Attr) :
    splitAttrs (A ++ B) = ((splitAttrs A).1 ++ (splitAttrs B).1,
      (splitAttrs A).2.1 ++ (splitAttrs B).2.1, (splitAttrs A).2.2 ++ (splitAttrs B).2.2) := by
  induction A with
  | nil => simp [splitAttrs]
  | cons a A ih =>
    simp only [List.cons_append, splitAttrs, ih]
    by_cases h1 : (a.ns == "") = true <;> by_cases h2 : (a.ns == harelNs) = true <;> simp [h1, h2]

theorem splitAttrs_scx (A : List Attr) (h : ∀ a ∈ A, a.ns = "") : splitAttrs A = (pairs A, [], []) := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [splitAttrs, pairs, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem splitAttrs_ext (as : List Extension) (h : ∀ x ∈ as, AttrExt x) :
    splitAttrs (extAttrs as) = ([], [], as) := by
  induction as with
  | nil => rfl
  | cons x as ih =>
    obtain ⟨v, hv, hp, h1, h2, -⟩ := h x (by simp)
    have ih := ih (fun y hy => h y (by simp [hy]))
    obtain ⟨ns, name, value, pos⟩ := x
    simp only at hv hp h1 h2; subst hv hp
    simp only [extAttrs, List.filterMap_cons] at ih ⊢
    simp [splitAttrs, h1, h2, ih]

theorem splitKids_text (j m : Nat) (T : String) (L : List XmlTree) :
    splitKids j (indexed m (textKid T ++ L)) =
      let r := splitKids j (indexed (m + countList (textKid T)) L); (r.1, T ++ r.2.1, r.2.2) := by
  unfold textKid
  split
  · next h => simp [String.isEmpty_iff.1 h, countList]
  · simp [indexed, splitKids, countList, count]

/-- The parts the importer reads from an element written by `node`. -/
theorem partsOf_node (i : Nat) (A : List Attr) (T : String) (K : List XmlTree) (xs : List Extension)
    (hA : ∀ a ∈ A, a.ns = "") (hK : ∀ k ∈ K, IsScx k) (hx : ExtsOk K.length xs) :
    let p := partsOf i (A ++ extAttrs xs) (textKid T ++ weave 0 K (extElems xs))
    p.attrs = pairs A ∧ p.harel = [] ∧ p.kids.map Prod.fst = K ∧ p.text = T ∧ p.exts = xs := by
  obtain ⟨as, es, rfl, has, hes, hs, -⟩ := hx
  have hX : ∀ x ∈ extElems es, IsForeign x.2 := by
    rw [extElems_eq es hes]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨attrs, kids, hv, hns, -⟩ := hes x hx
    exact ⟨x.ns, x.name, attrs.map (fun a => ⟨a.ns, a.name, a.value⟩), toXmlList kids,
      by simp [hv, toXml], hns⟩
  obtain ⟨h1, h2, h3⟩ := splitKids_weave K (extElems es) 0 (i + 1 + countList (textKid T)) hK hX
    (fun _ _ => Nat.zero_le _)
    (fun y hy => by
      rw [extElems_eq es hes] at hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      obtain ⟨-, -, -, -, hle, -⟩ := hes x hx
      simpa using hle)
    (by rw [extElems_eq es hes, List.pairwise_map]; exact hs)
  simp only [partsOf, extAttrs_append, extAttrs_elems es hes, List.append_nil, splitAttrs_append,
    splitAttrs_scx A hA, splitAttrs_ext as has, extElems_append, extElems_attrs as has,
    List.nil_append, splitKids_text]
  refine ⟨by simp, by simp, h1, by simp [h2], ?_⟩
  rw [h3, extElems_eq es hes, List.map_map]
  conv => rhs; rw [← List.map_id es]
  congr 1
  apply List.map_congr_left
  intro x hx
  obtain ⟨attrs, kids, hv, -⟩ := hes x hx
  obtain ⟨ns, name, value, pos⟩ := x
  simp only at hv; subst hv
  have := ofXml_toXml (.elem ns name attrs kids)
  simp only [toXml] at this
  simp [extOf, toXml, this]

/-- The parts the importer reads from a block element written by `el`. -/
theorem blockParts_el (i : Nat) (A : List Attr) (K : List XmlTree) (hA : ∀ a ∈ A, a.ns = "")
    (hK : ∀ k ∈ K, ∃ ns name attrs kids, k = .elem ns name attrs kids) :
    let p := blockParts i A K
    p.attrs = pairs A ∧ p.harel = [] ∧ p.kids.map Prod.fst = K ∧ p.text = "" ∧ p.exts = [] := by
  have key : ∀ (m : Nat) (K : List XmlTree), (∀ k ∈ K, ∃ ns name attrs kids, k = .elem ns name attrs kids) →
      (blockKids (indexed m K)).1.map Prod.fst = K ∧ (blockKids (indexed m K)).2 = "" := by
    intro m K hK
    induction K generalizing m with
    | nil => simp [indexed, blockKids]
    | cons k K ih =>
      obtain ⟨ns, name, attrs, kids, rfl⟩ := hK k (by simp)
      obtain ⟨h1, h2⟩ := ih (m + count (.elem ns name attrs kids)) (fun k hk => hK k (by simp [hk]))
      simp [indexed, blockKids, h1, h2]
  obtain ⟨h1, h2⟩ := key (i + 1) K hK
  simp [blockParts, splitAttrs_scx A hA, h1, h2]

/-! ## Attributes -/

theorem lookup_append (n : String) (A B : List (String × String)) :
    (A ++ B).lookup n = ((A.lookup n).or (B.lookup n)) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    obtain ⟨k, v⟩ := a
    by_cases h : n = k
    · subst h; simp [List.lookup]
    · simp [List.lookup, beq_false_of_ne h, ih]

theorem lookup_none (n : String) (A : List Attr) (h : ∀ a ∈ A, a.name ≠ n) : (pairs A).lookup n = none := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have := h a (by simp)
    simp [pairs, List.lookup, beq_false_of_ne this.symm] at ih ⊢
    exact ih (fun b hb => h b (by simp [hb]))

theorem lookup_single (n v : String) : (pairs [sAttr n v]).lookup n = some v := by
  simp [pairs, sAttr]

theorem find_allowed (A : List Attr) (allowed : List String) (h : ∀ a ∈ A, a.name ∈ allowed) :
    (pairs A).find? (fun a => !allowed.contains a.1) = none := by
  rw [List.find?_eq_none]
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  simp [h a ha]

/-- Reading a child list whose trees are `g` of the items `xs`. -/
theorem mapM_fst {α β : Type} (L : List (XmlTree × Nat)) (xs : List α) (g : α → XmlTree)
    (f : XmlTree × Nat → Imp β) (out : α → β) (hL : L.map Prod.fst = xs.map g)
    (hf : ∀ x ∈ xs, ∀ i, f (g x, i) = .ok (out x)) : L.mapM f = .ok (xs.map out) := by
  induction xs generalizing L with
  | nil => simp at hL; subst hL; rfl
  | cons x xs ih =>
    match L, hL with
    | (t, i) :: L, hL =>
      simp only [List.map_cons, List.cons.injEq] at hL
      obtain ⟨rfl, hL⟩ := hL
      simp [List.mapM_cons, hf x (by simp) i, ih L hL (fun y hy => hf y (by simp [hy]))]
      rfl

theorem filter_fst (q : XmlTree → Bool) (L : List (XmlTree × Nat)) :
    (L.filter (fun k => q k.1)).map Prod.fst = (L.map Prod.fst).filter q := by
  induction L with
  | nil => rfl
  | cons k L ih => by_cases h : q k.1 <;> simp [h, ih]

theorem named_fst (n : String) (L : List (XmlTree × Nat)) :
    (named n L).map Prod.fst = (L.map Prod.fst).filter (fun t => nameOf t == n) :=
  filter_fst (fun t => nameOf t == n) L

theorem textKid_empty : textKid "" = [] := rfl

theorem weave_nil (i : Nat) (K : List XmlTree) : weave i K [] = K := by
  induction K generalizing i with
  | nil => simp [weave]
  | cons k K ih => simp [weave, ih]

theorem partsOf_eq (i : Nat) (A : List Attr) (T : String) (K : List XmlTree) (xs : List Extension)
    (hA : ∀ a ∈ A, a.ns = "") (hK : ∀ k ∈ K, IsScx k) (hx : ExtsOk K.length xs) :
    ∃ L, L.map Prod.fst = K ∧
      partsOf i (A ++ extAttrs xs) (textKid T ++ weave 0 K (extElems xs)) = ⟨pairs A, [], L, T, xs⟩ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := partsOf_node i A T K xs hA hK hx
  generalize partsOf i (A ++ extAttrs xs) (textKid T ++ weave 0 K (extElems xs)) = P at h1 h2 h3 h4 h5 ⊢
  obtain ⟨a, b, c, d, e⟩ := P
  simp only at h1 h2 h3 h4 h5; subst h1 h2 h4 h5; exact ⟨c, h3, rfl⟩

theorem extsOk_nil (n : Nat) : ExtsOk n [] :=
  ⟨[], [], rfl, by simp, by simp, List.Pairwise.nil, by simp [extAttrs, Harel.Xml.attrKeys]⟩

theorem partsOf_plain (i : Nat) (A : List Attr) (T : String) (K : List XmlTree)
    (hA : ∀ a ∈ A, a.ns = "") (hK : ∀ k ∈ K, IsScx k) :
    ∃ L, L.map Prod.fst = K ∧ partsOf i A (textKid T ++ K) = ⟨pairs A, [], L, T, []⟩ := by
  have := partsOf_eq i A T K [] hA hK (extsOk_nil _)
  simpa [extAttrs, extElems, weave_nil] using this

theorem blockParts_eq (i : Nat) (A : List Attr) (K : List XmlTree) (hA : ∀ a ∈ A, a.ns = "")
    (hK : ∀ k ∈ K, ∃ ns name attrs kids, k = .elem ns name attrs kids) :
    ∃ L, L.map Prod.fst = K ∧ blockParts i A K = ⟨pairs A, [], L, "", []⟩ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := blockParts_el i A K hA hK
  generalize blockParts i A K = P at h1 h2 h3 h4 h5 ⊢
  obtain ⟨a, b, c, d, e⟩ := P
  simp only at h1 h2 h3 h4 h5; subst h1 h2 h4 h5; exact ⟨c, h3, rfl⟩

theorem check_ok (A : List Attr) (L : List (XmlTree × Nat)) (T : String) (xs : List Extension) (i : Nat)
    (attrs kids : List String) (text block : Bool) (hA : ∀ a ∈ A, a.name ∈ attrs)
    (hK : block = false → ∀ k ∈ L, nameOf k.1 ∈ kids) (hT : text = false → T.toList.all Harel.Xml.isWs) :
    (⟨pairs A, [], L, T, xs⟩ : Parts).check i attrs kids text block = .ok () := by
  unfold Parts.check
  simp only [find_allowed A attrs hA]
  have : (if block then [] else L).find? (fun k => !kids.contains (nameOf k.1)) = none := by
    cases block
    · rw [List.find?_eq_none]; intro k hk; simp [hK rfl k hk]
    · rfl
  simp only [this, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false]
  cases text
  · simp [hT rfl]
  · simp

theorem names_of {L : List (XmlTree × Nat)} {K : List XmlTree} (hL : L.map Prod.fst = K)
    {kids : List String} (h : ∀ k ∈ K, nameOf k ∈ kids) : ∀ k ∈ L, nameOf k.1 ∈ kids := by
  intro k hk; exact h k.1 (hL ▸ List.mem_map_of_mem hk)

variable {D : Datamodel} [DmCodec D] [LawfulDmCodec D]

theorem pe_print (i : Nat) (e : D.Expr) : pe i (pE e) = .ok e := by
  simp [pe, pE, LawfulDmCodec.parse_printExpr]

theorem pl_print (i : Nat) (l : D.Loc) : pl i (pL l) = .ok l := by
  simp [pl, pL, LawfulDmCodec.parse_printLoc]

theorem optE_print (i : Nat) (o : Option D.Expr) : optE i (o.map pE) = .ok o := by
  cases o <;> simp [optE, pe_print] <;> rfl

theorem optL_print (i : Nat) (o : Option D.Loc) : optL i (o.map pL) = .ok o := by
  cases o <;> simp [optL, pl_print] <;> rfl

/-! ## Leaves -/


/-! ## Attribute segments -/

theorem pairs_cons (a : Attr) (A : List Attr) : pairs (a :: A) = (a.name, a.value) :: pairs A := rfl
theorem pairs_nil : pairs [] = [] := rfl

theorem pairs_append (A B : List Attr) : pairs (A ++ B) = pairs A ++ pairs B := List.map_append

theorem lookup_sAttr (n m v : String) :
    (pairs [sAttr m v]).lookup n = if n = m then some v else none := by
  by_cases h : n = m
  · subst h; simp [pairs, sAttr]
  · simp [pairs, sAttr, beq_false_of_ne h, h]

theorem lookup_optA (n m : String) (o : Option String) :
    (pairs (optA m o)).lookup n = if n = m then o else none := by
  cases o with
  | none => simp [optA, pairs]
  | some v => simp [optA, lookup_sAttr]

theorem lookup_listA (n m : String) (ws : List String) :
    (pairs (listA m ws)).lookup n = if n = m then (if ws.isEmpty then none else some (unwords ws)) else none := by
  unfold listA; split <;> simp_all [pairs, sAttr]

omit [LawfulDmCodec D] in
theorem lookup_litOrExpr (n lit expr : String) (o : Option (LitOrExpr D)) :
    (pairs (litOrExpr lit expr o)).lookup n =
      match o with
      | none => none
      | some (.lit s) => if n = lit then some s else none
      | some (.expr e) => if n = expr then some (pE e) else none := by
  rcases o with _ | (s | e) <;> simp [litOrExpr, pairs, sAttr]

omit [LawfulDmCodec D] in
theorem lookup_idSpecA (n lit loc : String) (o : IdSpec D) :
    (pairs (idSpecA lit loc o)).lookup n =
      match o with
      | .none => none
      | .lit s => if n = lit then some s else none
      | .loc l => if n = loc then some (pL l) else none := by
  rcases o with _ | s | l <;> simp [idSpecA, pairs, sAttr]

theorem litOrExprI_rt (A : List Attr) (L : List (XmlTree × Nat)) (T : String) (xs : List Extension)
    (i : Nat) (lit expr : String) (o : Option (LitOrExpr D)) (hne : lit ≠ expr)
    (h1 : (pairs A).lookup lit = (pairs (litOrExpr lit expr o)).lookup lit)
    (h2 : (pairs A).lookup expr = (pairs (litOrExpr lit expr o)).lookup expr) :
    litOrExprI (⟨pairs A, [], L, T, xs⟩ : Parts) i lit expr = .ok o := by
  simp only [litOrExprI, Parts.get, h1, h2, lookup_litOrExpr]
  rcases o with _ | (s | e)
  · rfl
  · simp [Ne.symm hne]
  · simp [hne, pe_print]; rfl

theorem idSpecI_rt (A : List Attr) (L : List (XmlTree × Nat)) (T : String) (xs : List Extension)
    (i : Nat) (lit loc : String) (o : IdSpec D) (hne : lit ≠ loc)
    (h1 : (pairs A).lookup lit = (pairs (idSpecA lit loc o)).lookup lit)
    (h2 : (pairs A).lookup loc = (pairs (idSpecA lit loc o)).lookup loc) :
    idSpecI (⟨pairs A, [], L, T, xs⟩ : Parts) i lit loc = .ok o := by
  simp only [idSpecI, Parts.get, h1, h2, lookup_idSpecA]
  rcases o with _ | s | l
  · rfl
  · simp [Ne.symm hne]
  · simp [hne, pl_print]; rfl

theorem tokens_listA (ws : List String) (h : ∀ w ∈ ws, isToken w = true) :
    ((if ws.isEmpty then none else some (unwords ws)).map tokens).getD [] = ws := by
  cases ws with
  | nil => rfl
  | cons w ws => simp [tokens_unwords _ h]

theorem mapM_pl (i : Nat) (ls : List D.Loc) : (ls.map pL).mapM (pl i) = .ok ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, List.mapM_cons, pl_print, ih]; rfl

theorem locsI_rt (A : List Attr) (L : List (XmlTree × Nat)) (T : String) (xs : List Extension)
    (i : Nat) (n : String) (ls : List D.Loc) (hl : ∀ l ∈ ls, isToken (pL l) = true)
    (h : (pairs A).lookup n = (if (ls.map pL).isEmpty then none else some (unwords (ls.map pL)))) :
    locsI (⟨pairs A, [], L, T, xs⟩ : Parts) i n = .ok ls := by
  simp only [locsI, Parts.get, h]
  rw [tokens_listA _ (by simpa using hl), mapM_pl]

/-! ## Attribute segments: names and lookups -/

local infix:50 " <+ " => List.Sublist

/-- The names of attributes. -/
def aNames (A : List Attr) : List String := A.map (·.name)

/-- Attributes with no namespace. -/
def NoNs (A : List Attr) : Prop := ∀ a ∈ A, a.ns = ""

theorem aNames_append (A B : List Attr) : aNames (A ++ B) = aNames A ++ aNames B := List.map_append

theorem noNs_append {A B : List Attr} (hA : NoNs A) (hB : NoNs B) : NoNs (A ++ B) := by
  intro a ha; rcases List.mem_append.1 ha with h | h
  · exact hA a h
  · exact hB a h

theorem sub_sAttr (n v : String) : aNames [sAttr n v] <+ [n] := by simp [aNames, sAttr]
theorem sub_optA (n : String) (o : Option String) : aNames (optA n o) <+ [n] := by
  cases o <;> simp [aNames, optA, sAttr]
theorem sub_listA (n : String) (ws : List String) : aNames (listA n ws) <+ [n] := by
  unfold listA; split <;> simp [aNames, sAttr]
theorem sub_ite (b : Bool) (n v : String) : aNames (if b then [sAttr n v] else []) <+ [n] := by
  cases b <;> simp [aNames, sAttr]
omit [LawfulDmCodec D] in
theorem sub_litOrExpr (lit expr : String) (o : Option (LitOrExpr D)) :
    aNames (litOrExpr lit expr o) <+ [lit, expr] := by
  rcases o with _ | (s | e) <;> simp [aNames, litOrExpr, sAttr]
omit [LawfulDmCodec D] in
theorem sub_idSpecA (lit loc : String) (o : IdSpec D) : aNames (idSpecA lit loc o) <+ [lit, loc] := by
  rcases o with _ | s | l <;> simp [aNames, idSpecA, sAttr]

theorem noNs_sAttr (n v : String) : NoNs [sAttr n v] := by simp [NoNs, sAttr]
theorem noNs_optA (n : String) (o : Option String) : NoNs (optA n o) := by
  cases o <;> simp [NoNs, optA, sAttr]
theorem noNs_listA (n : String) (ws : List String) : NoNs (listA n ws) := by
  unfold listA; split <;> simp [NoNs, sAttr]
theorem noNs_ite (b : Bool) (n v : String) : NoNs (if b then [sAttr n v] else []) := by
  cases b <;> simp [NoNs, sAttr]
omit [LawfulDmCodec D] in
theorem noNs_litOrExpr (lit expr : String) (o : Option (LitOrExpr D)) : NoNs (litOrExpr lit expr o) := by
  rcases o with _ | (s | e) <;> simp [NoNs, litOrExpr, sAttr]
omit [LawfulDmCodec D] in
theorem noNs_idSpecA (lit loc : String) (o : IdSpec D) : NoNs (idSpecA lit loc o) := by
  rcases o with _ | s | l <;> simp [NoNs, idSpecA, sAttr]

theorem allowed_of_sub {A : List Attr} {N : List String} (h : aNames A <+ N) : ∀ a ∈ A, a.name ∈ N :=
  fun _ ha => h.subset (List.mem_map_of_mem ha)

theorem lookup_sub {A : List Attr} {N : List String} (h : aNames A <+ N) {n : String} (hn : n ∉ N) :
    (pairs A).lookup n = none :=
  lookup_none n A (fun a ha he => hn (he ▸ allowed_of_sub h a ha))

theorem lookup_sAttr_ne {n m : String} (v : String) (h : n ≠ m) : (pairs [sAttr m v]).lookup n = none :=
  lookup_sub (sub_sAttr m v) (by simpa using h)
theorem lookup_optA_ne {n m : String} (o : Option String) (h : n ≠ m) : (pairs (optA m o)).lookup n = none :=
  lookup_sub (sub_optA m o) (by simpa using h)
theorem lookup_listA_ne {n m : String} (ws : List String) (h : n ≠ m) :
    (pairs (listA m ws)).lookup n = none :=
  lookup_sub (sub_listA m ws) (by simpa using h)
theorem lookup_ite_ne {n m : String} (b : Bool) (v : String) (h : n ≠ m) :
    (pairs (if b then [sAttr m v] else [])).lookup n = none :=
  lookup_sub (sub_ite b m v) (by simpa using h)
omit [LawfulDmCodec D] in
theorem lookup_litOrExpr_ne {n lit expr : String} (o : Option (LitOrExpr D)) (h1 : n ≠ lit) (h2 : n ≠ expr) :
    (pairs (litOrExpr lit expr o)).lookup n = none :=
  lookup_sub (sub_litOrExpr lit expr o) (by simp [h1, h2])
omit [LawfulDmCodec D] in
theorem lookup_idSpecA_ne {n lit loc : String} (o : IdSpec D) (h1 : n ≠ lit) (h2 : n ≠ loc) :
    (pairs (idSpecA lit loc o)).lookup n = none :=
  lookup_sub (sub_idSpecA lit loc o) (by simp [h1, h2])

theorem lookup_ite (n m : String) (b : Bool) (v : String) :
    (pairs (if b then [sAttr m v] else [])).lookup n = if b ∧ n = m then some v else none := by
  cases b <;> simp [pairs, sAttr]

/-! ## Reading children -/

theorem filter_tt {α : Type} (l : List α) : l.filter (fun _ => true) = l := by
  induction l <;> simp_all [List.filter]
theorem filter_ff {α : Type} (l : List α) : l.filter (fun _ => false) = [] := by
  induction l <;> simp_all [List.filter]

theorem optOne_fst {α β : Type} (L : List (XmlTree × Nat)) (o : Option α) (g : α → XmlTree)
    (f : XmlTree × Nat → Imp β) (out : α → β) (hL : L.map Prod.fst = o.toList.map g)
    (hf : ∀ x ∈ o, ∀ i, f (g x, i) = .ok (out x)) : optOne f L = .ok (o.map out) := by
  cases o with
  | none => simp at hL; subst hL; rfl
  | some x =>
    match L, hL with
    | [(t, i)], hL =>
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hL
      subst hL
      simp [optOne, hf x rfl i]; rfl

theorem isScx_el (n : String) (A : List Attr) (K : List XmlTree) : IsScx (el n A K) := ⟨_, _, _, rfl⟩

/-! ## `<param>` and `<send>` -/

/-- A string of XML characters. -/
abbrev Txt (s : String) : Prop := Harel.Xml.isXmlText s = true

/-- A literal-or-expression attribute that can be written. -/
def LitTxt : Option (LitOrExpr D) → Prop
  | none => True
  | some (.lit s) => Txt s
  | some (.expr e) => Txt (pE e)

/-- An `id`/`idlocation` attribute that can be written. -/
def IdTxt : IdSpec D → Prop
  | .none => True
  | .lit s => Txt s
  | .loc l => Txt (pL l)


/-- A `<content>` that can be written: inline markup holds an element and is well-formed XML. -/
def ContentOk : Content D → Prop
  | .expr e => Txt (pE e)
  | .text s => Txt s
  | .markup m => m.any XNode.isElem = true ∧ Harel.Xml.WFNode (el "content" [] (toXmlList m))

omit [DmCodec D] [LawfulDmCodec D] in
theorem any_isElement_toXmlList : (m : List XNode) → (toXmlList m).any isElement = m.any XNode.isElem
  | [] => rfl
  | x :: xs => by
    cases x <;> simp [toXmlList, toXml, isElement, XNode.isElem, any_isElement_toXmlList xs]

omit [DmCodec D] [LawfulDmCodec D] in
theorem textKid_any (t : String) : (textKid t).any isElement = false := by
  unfold textKid; split <;> rfl

theorem content_rt (c : Content D) (hc : ContentOk c) (i : Nat) :
    onElem elabContent (contentX c, i) = .ok c := by
  cases c with
  | expr e =>
    obtain ⟨L, hL, hp⟩ := partsOf_plain i [sAttr "expr" (pE e)] "" [] (by simp [sAttr]) (by simp)
    simp only [textKid_empty, List.nil_append] at hp
    simp only [contentX, el, onElem, elabContent, hp]
    rw [check_ok _ _ _ _ _ _ _ _ _ (by simp [sAttr]) (fun _ => names_of hL (by simp)) (by simp)]
    simp [Parts.get, lookup_single, pe_print]
    rfl
  | text t =>
    obtain ⟨L, hL, hp⟩ := partsOf_plain i [] t [] (by simp) (by simp)
    simp only [List.append_nil] at hp
    simp only [contentX, el, onElem, elabContent, hp, textKid_any]
    rw [check_ok _ _ _ _ _ _ _ _ _ (by simp) (fun _ => names_of hL (by simp)) (by simp)]
    simp [Parts.get, pairs]
    rfl
  | markup m =>
    have hm : (toXmlList m).any isElement = true := by rw [any_isElement_toXmlList]; exact hc.1
    simp only [contentX, el, onElem, elabContent, hm, ofXmlList_toXmlList]
    rfl

/-- Conditions under which a `<param>` can be written. -/
structure ParamOk (p : Param D) : Prop where
  name : Txt p.name
  value : match p.value with | .inl e => Txt (pE e) | .inr l => Txt (pL l)
  exts : ExtsOk 0 p.extensions

theorem param_rt (q : Param D) (hq : ParamOk q) (i : Nat) : onElem elabParam (paramX q, i) = .ok q := by
  obtain ⟨name, value, xs⟩ := q
  have hx := hq.exts
  cases value with
  | inl e =>
    obtain ⟨L, hL, hp⟩ := partsOf_eq i [sAttr "name" name, sAttr "expr" (pE e)] "" [] xs
      (by simp [sAttr]) (by simp) hx
    simp only [paramX, node, el, onElem, elabParam, List.cons_append, List.nil_append] at hp ⊢
    rw [hp, check_ok _ _ _ _ _ _ _ _ _ (by simp [sAttr]) (fun _ => names_of hL (by simp)) (by simp)]
    simp [Parts.get, Parts.req, pairs, sAttr, pe_print, List.lookup, bind, Except.bind, Except.pure, pure]
    rfl
  | inr l =>
    obtain ⟨L, hL, hp⟩ := partsOf_eq i [sAttr "name" name, sAttr "location" (pL l)] "" [] xs
      (by simp [sAttr]) (by simp) hx
    simp only [paramX, node, el, onElem, elabParam, List.cons_append, List.nil_append] at hp ⊢
    rw [hp, check_ok _ _ _ _ _ _ _ _ _ (by simp [sAttr]) (fun _ => names_of hL (by simp)) (by simp)]
    simp [Parts.get, Parts.req, pairs, sAttr, pl_print, List.lookup, bind, Except.bind, Except.pure, pure]
    rfl

/-- Conditions under which a `<send>` can be written. -/
structure SendOk (s : Send D) : Prop where
  event : LitTxt s.event
  target : LitTxt s.target
  type : LitTxt s.type
  id : IdTxt s.id
  delay : LitTxt s.delay
  namelist : ∀ l ∈ s.namelist, isToken (pL l) = true
  params : ∀ p ∈ s.params, ParamOk p
  content : ∀ c ∈ s.content, ContentOk c
  exts : ExtsOk (s.params.length + s.content.toList.length) s.extensions

omit [LawfulDmCodec D] in
theorem nameOf_paramX (p : Param D) : nameOf (paramX p) = "param" := rfl
omit [LawfulDmCodec D] in
theorem nameOf_contentX (c : Content D) : nameOf (contentX c) = "content" := by cases c <;> rfl

omit [LawfulDmCodec D] in
theorem isScx_contentX (c : Content D) : IsScx (contentX c) := by cases c <;> exact isScx_el _ _ _

/-- The attributes of `<send>`. -/
def sendA (s : Send D) : List Attr :=
  litOrExpr "event" "eventexpr" s.event ++ litOrExpr "target" "targetexpr" s.target ++
    litOrExpr "type" "typeexpr" s.type ++ idSpecA "id" "idlocation" s.id ++
    litOrExpr "delay" "delayexpr" s.delay ++ listA "namelist" (s.namelist.map pL)

/-- The attribute names `<send>` allows. -/
abbrev sendN : List String := ["event", "eventexpr", "target", "targetexpr", "type", "typeexpr", "id",
  "idlocation", "delay", "delayexpr", "namelist"]

omit [LawfulDmCodec D] in
theorem sub_sendA (s : Send D) : aNames (sendA s) <+ sendN := by
  simp only [sendA, aNames_append]
  exact (((((sub_litOrExpr _ _ _).append (sub_litOrExpr _ _ _)).append (sub_litOrExpr _ _ _)).append
    (sub_idSpecA _ _ _)).append (sub_litOrExpr _ _ _)).append (sub_listA _ _)

omit [LawfulDmCodec D] in
theorem noNs_sendA (s : Send D) : NoNs (sendA s) :=
  noNs_append (noNs_append (noNs_append (noNs_append (noNs_append (noNs_litOrExpr _ _ _)
    (noNs_litOrExpr _ _ _)) (noNs_litOrExpr _ _ _)) (noNs_idSpecA _ _ _)) (noNs_litOrExpr _ _ _))
    (noNs_listA _ _)

theorem params_rt (L : List (XmlTree × Nat)) (ps : List (Param D)) (hps : ∀ p ∈ ps, ParamOk p)
    (hL : L.map Prod.fst = ps.map paramX) : L.mapM (onElem elabParam) = .ok ps := by
  have := mapM_fst L ps paramX (onElem elabParam) id hL (fun p hp i => param_rt p (hps p hp) i)
  simpa using this

theorem contents_rt (L : List (XmlTree × Nat)) (o : Option (Content D)) (ho : ∀ c ∈ o, ContentOk c)
    (hL : L.map Prod.fst = o.toList.map contentX) : optOne (onElem elabContent) L = .ok o := by
  have := optOne_fst L o contentX (onElem elabContent) id hL
    (fun c hc i => content_rt c (ho c hc) i)
  simpa using this

set_option linter.unusedSimpArgs false in
theorem send_rt (s : Send D) (hs : SendOk s) (i : Nat) : onElem elabSend (sendX s, i) = .ok s := by
  have hK : ∀ k ∈ s.params.map paramX ++ s.content.toList.map contentX, IsScx k := by
    intro k hk
    rcases List.mem_append.1 hk with h | h
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; exact isScx_el _ _ _
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h; exact isScx_contentX c
  obtain ⟨L, hL, hp⟩ := partsOf_eq i (sendA s) "" _ s.extensions (noNs_sendA s) hK
    (by simpa using hs.exts)
  have hsend : sendX s = node "send" (sendA s) "" (s.params.map paramX ++ s.content.toList.map contentX)
      s.extensions := rfl
  rw [hsend]
  simp only [node, el, onElem, elabSend]
  rw [hp, check_ok _ _ _ _ _ _ _ _ _ (allowed_of_sub (sub_sendA s))
    (fun _ => names_of hL (by
      intro k hk
      rcases List.mem_append.1 hk with h | h
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; simp [nameOf_paramX]
      · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h; simp [nameOf_contentX])) (by simp)]
  obtain ⟨event, target, type, id, delay, namelist, params, content, xs⟩ := s
  rw [litOrExprI_rt _ _ _ _ _ "event" "eventexpr" event (by decide)
      (by simp [sendA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne])
      (by simp [sendA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne]),
    litOrExprI_rt _ _ _ _ _ "target" "targetexpr" target (by decide)
      (by simp [sendA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne])
      (by simp [sendA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne]),
    litOrExprI_rt _ _ _ _ _ "type" "typeexpr" type (by decide)
      (by simp [sendA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne])
      (by simp [sendA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne]),
    idSpecI_rt _ _ _ _ _ "id" "idlocation" id (by decide)
      (by simp [sendA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne])
      (by simp [sendA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne]),
    litOrExprI_rt _ _ _ _ _ "delay" "delayexpr" delay (by decide)
      (by simp [sendA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne])
      (by simp [sendA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne]),
    locsI_rt _ _ _ _ _ "namelist" namelist hs.namelist
      (by simp [sendA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA]),
    params_rt _ params hs.params (by
      rw [named_fst, hL]; simp [List.filter_map, Function.comp_def, nameOf_paramX, nameOf_contentX, filter_tt,
        filter_ff]),
    contents_rt _ content hs.content (by
      rw [named_fst, hL]; simp [List.filter_map, Function.comp_def, nameOf_paramX, nameOf_contentX, filter_tt,
        filter_ff])]
  rfl

/-! ## Executable content -/

mutual
/-- Executable content that can be written. -/
def ActionOk : Action D → Prop
  | .raise e => Txt e
  | .log l e => (∀ s ∈ l, Txt s) ∧ (∀ x ∈ e, Txt (pE x))
  | .assign l (.expr e) => Txt (pL l) ∧ Txt (pE e)
  | .assign l (.text s) => Txt (pL l) ∧ Txt s ∧ s.toList.all Harel.Xml.isWs = false
  | .assign l (.markup m) => Txt (pL l) ∧ m.any XNode.isElem = true ∧
      Harel.Xml.WFNode (el "assign" [sAttr "location" (pL l)] (toXmlList m))
  | .script e => Txt (pE e)
  | .cond [] => False
  | .cond (.mk g b :: cs) => (∀ x ∈ g, Txt (pE x)) ∧ ActionsOk b ∧ ClausesOk cs
  | .foreach a i x b => Txt (pE a) ∧ Txt (pL i) ∧ (∀ y ∈ x, Txt (pL y)) ∧ ActionsOk b
  | .send s => SendOk s
  | .cancel s => LitTxt (some s)
  | .foreign x => ∃ attrs kids, x.value = .elem (.elem x.ns x.name attrs kids) ∧ x.ns ≠ scxmlNs ∧
      x.position = 0 ∧ Harel.Xml.WFNode (toXml (.elem x.ns x.name attrs kids))
/-- A block that can be written. -/
def ActionsOk : List (Action D) → Prop
  | [] => True
  | a :: as => ActionOk a ∧ ActionsOk as
/-- `<if>` clauses after the first that can be written. -/
def ClausesOk : List (Clause D) → Prop
  | [] => True
  | .mk g b :: cs => (∀ x ∈ g, Txt (pE x)) ∧ ActionsOk b ∧ ClausesOk cs
end

theorem count_el (n : String) (A : List Attr) (K : List XmlTree) :
    count (el n A K) = countList K + 1 := rfl

theorem countList_append (A B : List XmlTree) : countList (A ++ B) = countList A + countList B := by
  induction A with
  | nil => simp [countList]
  | cons a A ih => simp [countList, ih, Nat.add_assoc]

omit [LawfulDmCodec D] in
set_option linter.unusedSimpArgs false in
theorem raise_rt (e : String) (n i : Nat) :
    elabAction (D := D) (n + 1) (actionX (D := D) (.raise e), i) = .ok (.raise e) := by
  obtain ⟨L, hL, hp⟩ := partsOf_plain i [sAttr "event" e] "" [] (noNs_sAttr _ _) (by simp)
  simp only [textKid_empty, List.nil_append] at hp
  simp only [actionX, el, elabAction, hp]
  rw [check_ok _ _ _ _ _ _ _ _ _ (by simp [sAttr]) (fun _ => names_of hL (by simp)) (by simp)]
  simp [Parts.req, Parts.get, pairs, sAttr, bind, Except.bind, pure, Except.pure]

/-- Is a tree an element? -/
def IsElem (t : XmlTree) : Prop := ∃ ns name attrs kids, t = .elem ns name attrs kids

omit [LawfulDmCodec D] in
theorem actionX_elem (a : Action D) (h : ActionOk a) : IsElem (actionX a) ∧ ∀ i, isMarker (actionX a, i) = false := by
  cases a with
  | foreign x =>
    obtain ⟨attrs, kids, hv, hns, -⟩ := h
    simp only [actionX, foreignX, hv, toXml]
    exact ⟨⟨_, _, _, _, rfl⟩, fun i => by simp [isMarker, hns]⟩
  | cond cs =>
    cases cs with
    | nil => exact absurd h id
    | cons c cs => obtain ⟨g, b⟩ := c; exact ⟨⟨_, _, _, _, rfl⟩, fun i => by simp [actionX, el, isMarker]⟩
  | send s => exact ⟨⟨_, _, _, _, rfl⟩, fun i => by simp [actionX, sendX, node, el, isMarker]⟩
  | assign l v => cases v <;> exact ⟨⟨_, _, _, _, rfl⟩, fun i => by simp [actionX, el, isMarker]⟩
  | _ => exact ⟨⟨_, _, _, _, rfl⟩, fun i => by simp [actionX, el, isMarker]⟩

omit [LawfulDmCodec D] in
theorem actionsX_cons (a : Action D) (b : List (Action D)) : actionsX (a :: b) = actionX a :: actionsX b := by
  simp [actionsX]

omit [LawfulDmCodec D] in
theorem actionsX_elem (b : List (Action D)) (h : ActionsOk b) :
    ∀ t ∈ actionsX b, IsElem t ∧ ∀ i, isMarker (t, i) = false := by
  induction b with
  | nil => simp [actionsX]
  | cons a b ih =>
    obtain ⟨ha, hb⟩ := h
    intro t ht
    rw [actionsX_cons] at ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact actionX_elem a ha
    · exact ih hb t ht

omit [LawfulDmCodec D] in
theorem clausesX_elem (cs : List (Clause D)) (h : ClausesOk cs) : ∀ t ∈ clausesX cs, IsElem t := by
  induction cs with
  | nil => simp [clausesX]
  | cons c cs ih =>
    obtain ⟨g, b⟩ := c
    obtain ⟨-, hb, hcs⟩ := h
    intro t ht
    simp only [clausesX, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | ht | ht
    · cases g <;> exact ⟨_, _, _, _, rfl⟩
    · exact (actionsX_elem b hb t ht).1
    · exact ih hcs t ht

theorem segments_append {α : Type} (p : α → Bool) (A B : List α) (h : ∀ x ∈ A, p x = false) :
    segments p (A ++ B) = (A ++ (segments p B).1, (segments p B).2) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.cons_append, segments, h a (by simp), ih (fun x hx => h x (by simp [hx]))]
    simp

omit [LawfulDmCodec D] in
theorem count_pos (a : Action D) (h : ActionOk a) : 0 < count (actionX a) := by
  obtain ⟨⟨ns, name, attrs, kids, he⟩, -⟩ := actionX_elem a h
  rw [he]; simp [count]

theorem count_le_of_mem {t : XmlTree} {K : List XmlTree} (h : t ∈ K) : count t ≤ countList K := by
  induction K with
  | nil => simp at h
  | cons k K ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp [countList]
    · have := ih h; simp [countList]; omega

set_option linter.unusedSimpArgs false in
theorem markerGuard_rt (g : Option D.Expr) (hg : ∀ x ∈ g, Txt (pE x)) (j : Nat) :
    markerGuard (D := D) (markerX g, j) = .ok g := by
  cases g with
  | none =>
    obtain ⟨L, hL, hp⟩ := partsOf_plain j [] "" [] (by simp) (by simp)
    simp only [textKid_empty, List.nil_append] at hp
    simp only [markerX, el, markerGuard, hp]
    rw [check_ok _ _ _ _ _ _ _ _ _ (by simp) (fun _ => names_of hL (by simp)) (by simp)]
    simp [bind, Except.bind, pure, Except.pure]
  | some e =>
    obtain ⟨L, hL, hp⟩ := partsOf_plain j [sAttr "cond" (pE e)] "" [] (noNs_sAttr _ _) (by simp)
    simp only [textKid_empty, List.nil_append] at hp
    simp only [markerX, el, markerGuard, hp, show ("elseif" == "else") = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [check_ok _ _ _ _ _ _ _ _ _ (by simp [sAttr]) (fun _ => names_of hL (by simp)) (by simp)]
    simp [Parts.req, Parts.get, pairs, sAttr, pe_print, bind, Except.bind, pure, Except.pure]
    rfl

set_option linter.unusedSimpArgs false in
set_option linter.unusedSectionVars false in
mutual
theorem action_rt : (a : Action D) → ActionOk a → ∀ n i, count (actionX a) ≤ n →
    elabAction n (actionX a, i) = .ok a
  | a, h, 0, i, hc => absurd hc (by have := count_pos a h; omega)
  | .raise e, _, n + 1, i, _ => raise_rt e n i
  | .log l e, _, n + 1, i, _ => by
    obtain ⟨L, hL, hp⟩ := partsOf_plain i (optA "label" l ++ optA "expr" (e.map pE)) "" []
      (noNs_append (noNs_optA _ _) (noNs_optA _ _)) (by simp)
    simp only [textKid_empty, List.nil_append] at hp
    simp only [actionX, el, elabAction, hp]
    rw [check_ok _ _ _ _ _ _ _ _ _ (allowed_of_sub (by
      rw [aNames_append]; exact (sub_optA "label" l).append (sub_optA "expr" _)))
      (fun _ => names_of hL (by simp)) (by simp)]
    simp [Parts.get, pairs_append, lookup_append, lookup_optA, optE_print, bind, Except.bind, pure,
      Except.pure]
  | .assign l (.expr e), _, n + 1, i, _ => by
    obtain ⟨L, hL, hp⟩ := partsOf_plain i [sAttr "location" (pL l), sAttr "expr" (pE e)] "" []
      (by simp [sAttr]) (by simp)
    simp only [textKid_empty, List.nil_append] at hp
    simp only [actionX, el, elabAction, hp, List.any_nil, Bool.false_eq_true, ite_false]
    rw [check_ok [sAttr "location" (pL l), sAttr "expr" (pE e)] L "" [] i ["location", "expr"] [] true false
      (by simp [sAttr]) (fun _ => names_of hL (by simp)) (by simp)]
    simp [Parts.req, Parts.get, pairs, sAttr, pe_print, pl_print, List.lookup, bind, Except.bind,
      pure, Except.pure]
  | .assign l (.text s), h, n + 1, i, _ => by
    obtain ⟨L, hL, hp⟩ := partsOf_plain i [sAttr "location" (pL l)] s [] (by simp [sAttr]) (by simp)
    simp only [List.append_nil] at hp
    simp only [actionX, el, elabAction, hp, textKid_any, Bool.false_eq_true, ite_false]
    rw [check_ok [sAttr "location" (pL l)] L s [] i ["location", "expr"] [] true false
      (by simp [sAttr]) (fun _ => names_of hL (by simp)) (by simp)]
    simp [Parts.req, Parts.get, pairs, sAttr, pl_print, List.lookup, bind, Except.bind,
      pure, Except.pure, h.2.2]
  | .assign l (.markup m), h, n + 1, i, _ => by
    have hm : (toXmlList m).any isElement = true := by rw [any_isElement_toXmlList]; exact h.2.1
    obtain ⟨L, hL, hp⟩ := partsOf_plain i [sAttr "location" (pL l)] "" [] (by simp [sAttr]) (by simp)
    simp only [textKid_empty, List.append_nil] at hp
    simp only [actionX, el, elabAction, hm, ofXmlList_toXmlList, bne_self_eq_false, Bool.false_eq_true,
      ite_false, ite_true, hp]
    rw [check_ok [sAttr "location" (pL l)] L "" [] i ["location"] [] false false
      (by simp [sAttr]) (fun _ => names_of hL (by simp)) (by simp)]
    simp [Parts.req, Parts.get, pairs, sAttr, pl_print, List.lookup, bind, Except.bind,
      pure, Except.pure]
  | .script e, _, n + 1, i, _ => by
    obtain ⟨L, hL, hp⟩ := partsOf_plain i [] (pE e) [] (by simp) (by simp)
    simp only [List.append_nil] at hp
    simp only [actionX, el, elabAction, hp]
    rw [check_ok _ _ _ _ _ _ _ _ _ (by simp) (fun _ => names_of hL (by simp)) (by simp)]
    simp [pe_print, bind, Except.bind, pure, Except.pure]
  | .send s, h, n + 1, i, _ => by
    have hs := send_rt s h i
    simp only [sendX, node, el, onElem] at hs
    simp only [actionX, sendX, node, el, elabAction, hs]
    rfl
  | .cancel s, _, n + 1, i, _ => by
    obtain ⟨L, hL, hp⟩ := partsOf_plain i (litOrExpr "sendid" "sendidexpr" (some s)) "" []
      (noNs_litOrExpr _ _ _) (by simp)
    simp only [textKid_empty, List.nil_append] at hp
    simp only [actionX, el, elabAction, hp]
    rw [check_ok _ _ _ _ _ _ _ _ _ (allowed_of_sub (sub_litOrExpr _ _ _))
      (fun _ => names_of hL (by simp)) (by simp)]
    rw [litOrExprI_rt _ _ _ _ _ "sendid" "sendidexpr" (some s) (by decide) rfl rfl]
    rfl
  | .foreign x, h, n + 1, i, _ => by
    obtain ⟨attrs, kids, hv, hns, hpos, -⟩ := h
    obtain ⟨ns, name, value, pos⟩ := x
    simp only at hv hns hpos; subst hv hpos
    have := ofXml_toXml (.elem ns name attrs kids)
    simp only [actionX, foreignX, toXml] at this ⊢
    simp [elabAction, hns, this]
  | .foreach a x ix b, h, n + 1, i, hc => by
    obtain ⟨-, -, -, hb⟩ := h
    have hE := actionsX_elem b hb
    obtain ⟨L, hL, hp⟩ := blockParts_eq i ([sAttr "array" (pE a), sAttr "item" (pL x)] ++
      optA "index" (ix.map pL)) (actionsX b) (noNs_append (by simp [NoNs, sAttr]) (noNs_optA _ _))
      (fun t ht => (hE t ht).1)
    simp only [actionX, el, elabAction, hp]
    rw [check_ok _ _ _ _ _ _ _ _ _ (allowed_of_sub (by
      rw [aNames_append]
      exact List.Sublist.append (by simp [aNames, sAttr]) (sub_optA "index" _)
        (l₁ := ["array", "item"]) (l₂ := ["array", "item"]) |>.trans (by simp)))
      (fun h => absurd h (by simp)) (by simp)]
    have hc' : countList (actionsX b) ≤ n := by simp [actionX, count_el] at hc; omega
    simp [Parts.req, Parts.get, pairs_append, lookup_append, pairs_cons, pairs_nil, sAttr, pe_print,
      pl_print, List.lookup, lookup_optA, optL_print, actions_rt b hb n L hL hc', bind, Except.bind, pure, Except.pure]
  | .cond [], h, n + 1, i, _ => absurd h id
  | .cond (.mk g b :: cs), h, n + 1, i, hc => by
    obtain ⟨hg, hb, hcs⟩ := h
    obtain ⟨L, hL, hp⟩ := blockParts_eq i (optA "cond" (g.map pE)) (actionsX b ++ clausesX cs)
      (noNs_optA _ _) (fun t ht => by
        rcases List.mem_append.1 ht with ht | ht
        · exact (actionsX_elem b hb t ht).1
        · exact clausesX_elem cs hcs t ht)
    obtain ⟨L1, L2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hL
    have hc1 : countList (actionsX b) ≤ n := by
      simp [actionX, count_el, countList_append] at hc; omega
    have hc2 : countList (clausesX cs) ≤ n := by
      simp [actionX, count_el, countList_append] at hc; omega
    obtain ⟨hs1, hs2⟩ := clauses_rt cs hcs n L2 h2 hc2
    have hseg : segments isMarker (L1 ++ L2) = (L1, (segments isMarker L2).2) := by
      rw [segments_append _ _ _ (fun k hk => by
        have := (actionsX_elem b hb k.1 (h1 ▸ List.mem_map_of_mem hk)).2 k.2
        simpa using this), hs1, List.append_nil]
    simp only [actionX, el, elabAction, hp]
    rw [check_ok _ _ _ _ _ _ _ _ _ (allowed_of_sub (sub_optA "cond" _))
      (fun h => absurd h (by simp)) (by simp)]
    simp only [hseg]
    rw [hs2]
    · simp [Parts.get, lookup_optA, optE_print, actions_rt b hb n L1 h1 hc1, bind,
        Except.bind, pure, Except.pure]
    · intro m ks; rfl
theorem actions_rt : (b : List (Action D)) → ActionsOk b → ∀ n (L : List (XmlTree × Nat)),
    L.map Prod.fst = actionsX b → countList (actionsX b) ≤ n → L.mapM (elabAction n) = .ok b
  | [], _, n, L, hL, _ => by simp [actionsX] at hL; subst hL; rfl
  | a :: b, h, n, L, hL, hc => by
    obtain ⟨ha, hb⟩ := h
    rw [actionsX_cons] at hL hc
    match L, hL with
    | (t, j) :: L, hL =>
      simp only [List.map_cons, List.cons.injEq] at hL
      obtain ⟨rfl, hL⟩ := hL
      simp only [countList] at hc
      simp [List.mapM_cons, action_rt a ha n j (by omega), actions_rt b hb n L hL (by omega),
        bind, Except.bind, pure, Except.pure]
theorem clauses_rt : (cs : List (Clause D)) → ClausesOk cs → ∀ n (L : List (XmlTree × Nat)),
    L.map Prod.fst = clausesX cs → countList (clausesX cs) ≤ n →
    (segments isMarker L).1 = [] ∧ ∀ f : (XmlTree × Nat) × List (XmlTree × Nat) → Imp (Clause D),
      (∀ m ks, f (m, ks) = (do return Clause.mk (← markerGuard m) (← ks.mapM (elabAction n)))) →
      (segments isMarker L).2.mapM f = .ok cs
  | [], _, n, L, hL, _ => by simp [clausesX] at hL; subst hL; exact ⟨rfl, fun _ _ => rfl⟩
  | .mk g b :: cs, h, n, L, hL, hc => by
    obtain ⟨hg, hb, hcs⟩ := h
    simp only [clausesX] at hL hc
    match L, hL with
    | (m, j) :: L, hL =>
      simp only [List.map_cons, List.cons.injEq] at hL
      obtain ⟨rfl, hL⟩ := hL
      obtain ⟨L1, L2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hL
      simp only [countList, countList_append] at hc
      obtain ⟨hs1, hs2⟩ := clauses_rt cs hcs n L2 h2 (by omega)
      have hseg : segments isMarker (L1 ++ L2) = (L1, (segments isMarker L2).2) := by
        rw [segments_append _ _ _ (fun k hk => by
          have := (actionsX_elem b hb k.1 (h1 ▸ List.mem_map_of_mem hk)).2 k.2
          simpa using this), hs1, List.append_nil]
      have hm : isMarker (markerX (D := D) g, j) = true := by cases g <;> simp [markerX, el, isMarker]
      refine ⟨by simp [segments, hseg, hm], fun f hf => ?_⟩
      simp [segments, hseg, hm, List.mapM_cons, hf, markerGuard_rt g hg j, hs2 f hf,
        actions_rt b hb n L1 h1 (by omega), bind, Except.bind, pure, Except.pure]
end

/-! ## Transitions and blocks -/

theorem blockParts_ext (i : Nat) (A : List Attr) (K : List XmlTree) (xs : List Extension)
    (hA : NoNs A) (hK : ∀ k ∈ K, IsElem k) (hx : ∀ x ∈ xs, AttrExt x) :
    ∃ L, L.map Prod.fst = K ∧ blockParts i (A ++ extAttrs xs) K = ⟨pairs A, [], L, "", xs⟩ := by
  obtain ⟨L, hL, hp⟩ := blockParts_eq i A K hA hK
  refine ⟨L, hL, ?_⟩
  simp only [blockParts, Parts.mk.injEq] at hp ⊢
  simp [splitAttrs_append, splitAttrs_scx A hA, splitAttrs_ext xs hx, hp]

/-- Conditions under which a `<transition>` can be written. -/
structure TransitionOk (t : Transition D) : Prop where
  events : ∀ e ∈ t.events, isToken e = true
  cond : ∀ x ∈ t.cond, Txt (pE x)
  targets : ∀ s ∈ t.targets, isToken s = true
  body : ActionsOk t.body
  exts : ∀ x ∈ t.extensions, AttrExt x
  keys : (Harel.Xml.attrKeys (extAttrs t.extensions)).Nodup

/-- The attributes of `<transition>`. -/
def transA (t : Transition D) : List Attr :=
  listA "event" t.events ++ optA "cond" (t.cond.map pE) ++ listA "target" t.targets ++
    (if t.internal then [sAttr "type" "internal"] else [])

omit [LawfulDmCodec D] in
theorem sub_transA (t : Transition D) : aNames (transA t) <+ ["event", "cond", "target", "type"] := by
  simp only [transA, aNames_append]
  exact (((sub_listA _ _).append (sub_optA _ _)).append (sub_listA _ _)).append (sub_ite _ _ _)

omit [LawfulDmCodec D] in
theorem noNs_transA (t : Transition D) : NoNs (transA t) :=
  noNs_append (noNs_append (noNs_append (noNs_listA _ _) (noNs_optA _ _)) (noNs_listA _ _))
    (noNs_ite _ _ _)

set_option linter.unusedSimpArgs false in
theorem transition_rt (t : Transition D) (ht : TransitionOk t) (n i : Nat)
    (hc : countList (actionsX t.body) ≤ n) : onElem (elabTransition n) (transitionX t, i) = .ok t := by
  have hE := actionsX_elem t.body ht.body
  obtain ⟨L, hL, hp⟩ := blockParts_ext i (transA t) (actionsX t.body) t.extensions (noNs_transA t)
    (fun k hk => (hE k hk).1) ht.exts
  have hx : extElems t.extensions = [] := extElems_attrs _ ht.exts
  have htx : transitionX t = el "transition" (transA t ++ extAttrs t.extensions) (actionsX t.body) := by
    simp [transitionX, node, hx, weave_nil, textKid_empty, transA]
  rw [htx]
  simp only [el, onElem, elabTransition, hp]
  rw [check_ok _ _ _ _ _ _ _ _ _ (allowed_of_sub (sub_transA t)) (fun h => absurd h (by simp)) (by simp)]
  obtain ⟨events, cond, targets, internal, body, xs⟩ := t
  have h1 := tokens_listA events ht.events
  have h2 := tokens_listA targets ht.targets
  simp only [List.isEmpty_iff] at h1 h2
  cases internal <;>
  simp [Parts.get, transA, pairs_append, lookup_append, lookup_listA, lookup_optA, lookup_ite,
    lookup_sAttr,
    lookup_listA_ne, lookup_optA_ne, optE_print, h1, h2, actions_rt body ht.body n L hL hc, bind,
    Except.bind, pure, Except.pure] <;> rfl

set_option linter.unusedSimpArgs false in
theorem block_rt (b : List (Action D)) (hb : ActionsOk b) (n i : Nat) (hc : countList (actionsX b) ≤ n)
    (name : String) : onElem (elabBlock n) (el name [] (actionsX b), i) = .ok b := by
  obtain ⟨L, hL, hp⟩ := blockParts_eq i [] (actionsX b) (by simp) (fun k hk => (actionsX_elem b hb k hk).1)
  simp only [el, onElem, elabBlock, hp]
  rw [check_ok _ _ _ _ _ _ _ _ _ (by simp) (fun h => absurd h (by simp)) (by simp)]
  simp [actions_rt b hb n L hL hc, bind, Except.bind, pure, Except.pure]

/-! ## Data -/

/-- Conditions under which a `<data>` can be written. -/
structure DataOk (d : DataDecl D) : Prop where
  id : Txt d.id
  expr : ∀ x ∈ d.expr, Txt (pE x)
  src : ∀ x ∈ d.src, Txt x
  content : match d.content with
    | none => True
    | some (.text s) => s ≠ "" ∧ Txt s
    | some (.expr e) => Txt (pE e)
    | some (.markup m) => ContentOk (D := D) (.markup m)
  exts : ExtsOk (match d.content with | some (.expr _) => 1 | some (.markup _) => 1 | _ => 0) d.extensions
  /-- No extension is in no namespace: such elements would read back as a markup value. -/
  extNs : ∀ x ∈ d.extensions, x.ns ≠ ""

set_option linter.unusedSimpArgs false in
theorem data_rt (d : DataDecl D) (hd : DataOk d) (i : Nat) : onElem elabData (dataX d, i) = .ok d := by
  obtain ⟨id, expr, src, content, xs⟩ := d
  have hA : NoNs (sAttr "id" id :: optA "expr" (expr.map pE) ++ optA "src" src) :=
    noNs_append (noNs_append (noNs_sAttr _ _) (noNs_optA _ _)) (noNs_optA _ _)
  have hS : aNames (sAttr "id" id :: optA "expr" (expr.map pE) ++ optA "src" src) <+ ["id", "expr", "src"] := by
    rw [aNames_append, show sAttr "id" id :: optA "expr" (expr.map pE) =
      [sAttr "id" id] ++ optA "expr" (expr.map pE) from rfl, aNames_append]
    exact ((sub_sAttr _ _).append (sub_optA _ _)).append (sub_optA _ _)
  have hx := hd.exts
  have hc := hd.content
  have hne : xs.any (fun x => x.ns == "") = false := by
    simp only [List.any_eq_false, beq_iff_eq]; exact hd.extNs
  rcases content with _ | (e | s | m)
  · obtain ⟨L, hL, hp⟩ := partsOf_eq i _ "" [] xs hA (by simp) (by simpa using hx)
    simp only [dataX, node, el, onElem, elabData, hp, hne]
    rw [check_ok _ _ _ _ _ _ _ _ _ (allowed_of_sub hS) (fun _ => names_of hL (by simp)) (by simp)]
    simp [named, hL, Parts.get, Parts.req, pairs_append, lookup_append, pairs_cons, lookup_optA,
      lookup_optA_ne, optE_print, List.lookup, sAttr, bind, Except.bind, pure, Except.pure]
    have : L = [] := by simpa using hL
    subst this; simp [List.filter, bind, Except.bind, pure, Except.pure]
  · obtain ⟨L, hL, hp⟩ := partsOf_eq i _ "" [contentX (.expr e)] xs hA
      (fun k hk => by simp at hk; subst hk; exact isScx_contentX _) (by simpa using hx)
    simp only [dataX, node, el, onElem, elabData, hp, hne]
    rw [check_ok _ _ _ _ _ _ _ _ _ (allowed_of_sub hS) (fun _ => names_of hL (by simp [nameOf_contentX]))
      (by simp)]
    match L, hL with
    | [(k, j)], hL =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hL
      subst hL
      have := content_rt (.expr e) hc j
      simp only [contentX, el, onElem, sAttr] at this
      simp [contentX, el, nameOf, this, named, nameOf_contentX, List.filter, this, Parts.get, Parts.req, pairs_append,
        lookup_append, pairs_cons, lookup_optA, lookup_optA_ne, optE_print, List.lookup, sAttr, bind,
        Except.bind, pure, Except.pure]
      rfl
  · obtain ⟨L, hL, hp⟩ := partsOf_eq i _ s [] xs hA (by simp) (by simpa using hx)
    simp only [dataX, node, el, onElem, elabData, hp, hne]
    rw [check_ok _ _ _ _ _ _ _ _ _ (allowed_of_sub hS) (fun _ => names_of hL (by simp)) (by simp)]
    have : L = [] := by simpa using hL
    subst this
    simp [named, List.filter, hc.1, Parts.get, Parts.req, pairs_append, lookup_append, pairs_cons,
      lookup_optA, lookup_optA_ne, optE_print, List.lookup, sAttr, bind, Except.bind, pure, Except.pure]
  · obtain ⟨L, hL, hp⟩ := partsOf_eq i _ "" [contentX (D := D) (.markup m)] xs hA
      (fun k hk => by simp at hk; subst hk; exact isScx_contentX (D := D) _) (by simpa using hx)
    simp only [dataX, node, el, onElem, elabData, hp, hne]
    rw [check_ok _ _ _ _ _ _ _ _ _ (allowed_of_sub hS) (fun _ => names_of hL (by simp [nameOf_contentX]))
      (by simp)]
    match L, hL with
    | [(k, j)], hL =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hL
      subst hL
      have := content_rt (.markup m) hc j
      simp only [contentX, el, onElem, sAttr] at this
      simp [contentX, el, nameOf, this, named, nameOf_contentX, List.filter, this, Parts.get, Parts.req, pairs_append,
        lookup_append, pairs_cons, lookup_optA, lookup_optA_ne, optE_print, List.lookup, sAttr, bind,
        Except.bind, pure, Except.pure]
      rfl

theorem nameOf_el (n : String) (A : List Attr) (K : List XmlTree) : nameOf (el n A K) = n := rfl

omit [LawfulDmCodec D] in
theorem isScx_dataX (d : DataDecl D) : IsScx (dataX d) := isScx_el _ _ _

omit [LawfulDmCodec D] in
theorem isScx_paramX (p : Param D) : IsScx (paramX p) := isScx_el _ _ _

set_option linter.unusedSimpArgs false in
theorem datamodel_rt (ds : List (DataDecl D)) (hds : ∀ d ∈ ds, DataOk d) (L : List (XmlTree × Nat))
    (hL : L.map Prod.fst = datamodelX ds) : elabDatamodel L = .ok ds := by
  unfold datamodelX at hL
  split at hL
  · next h =>
    simp at hL h; subst hL h; rfl
  · match L, hL with
    | [(t, j)], hL =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hL
      subst hL
      obtain ⟨K, hK, hp⟩ := partsOf_plain j [] "" (ds.map dataX) (by simp)
        (fun k hk => by obtain ⟨d, -, rfl⟩ := List.mem_map.1 hk; exact isScx_dataX d)
      simp only [textKid_empty, List.nil_append] at hp
      have hm := mapM_fst K ds dataX (onElem elabData) id hK (fun d hd i => data_rt d (hds d hd) i)
      simp only [elabDatamodel, List.mapM_cons, List.mapM_nil, el, onElem, hp]
      rw [check_ok _ _ _ _ _ _ _ _ _ (by simp) (fun _ => names_of hK (by
        intro k hk; obtain ⟨d, -, rfl⟩ := List.mem_map.1 hk; simp [dataX, node, el, nameOf])) (by simp)]
      simp [hm, bind, Except.bind, pure, Except.pure]

/-- Conditions under which a `<donedata>` can be written. -/
structure DoneDataOk (d : DoneData D) : Prop where
  content : ∀ c ∈ d.content, ContentOk c
  params : ∀ p ∈ d.params, ParamOk p

set_option linter.unusedSimpArgs false in
theorem donedata_rt (d : DoneData D) (hd : DoneDataOk d) (i : Nat) :
    onElem elabDoneData (donedataX d, i) = .ok d := by
  obtain ⟨content, params⟩ := d
  obtain ⟨L, hL, hp⟩ := partsOf_plain i [] "" (content.toList.map contentX ++ params.map paramX)
    (by simp) (fun k hk => by
      rcases List.mem_append.1 hk with h | h
      · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h; exact isScx_contentX c
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; exact isScx_paramX p)
  simp only [textKid_empty, List.nil_append] at hp
  simp only [donedataX, el, onElem, elabDoneData, hp]
  rw [check_ok _ _ _ _ _ _ _ _ _ (by simp) (fun _ => names_of hL (by
    intro k hk
    rcases List.mem_append.1 hk with h | h
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h; simp [nameOf_contentX]
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; simp [nameOf_paramX])) (by simp)]
  have hc := contents_rt (named "content" L) content hd.content (by
    rw [named_fst, hL]; simp [List.filter_map, Function.comp_def, nameOf_paramX, nameOf_contentX,
      filter_tt, filter_ff])
  have hps := params_rt (named "param" L) params hd.params (by
    rw [named_fst, hL]; simp [List.filter_map, Function.comp_def, nameOf_paramX, nameOf_contentX,
      filter_tt, filter_ff])
  simp [hc, hps, bind, Except.bind, pure, Except.pure]

/-! ## `<invoke>` -/

/-- Conditions under which an `<invoke>` can be written. -/
structure InvokeOk (v : Invoke D) : Prop where
  type : LitTxt v.type
  src : LitTxt v.src
  id : IdTxt v.id
  namelist : ∀ l ∈ v.namelist, isToken (pL l) = true
  params : ∀ p ∈ v.params, ParamOk p
  content : ∀ c ∈ v.content, ContentOk c
  finalize : ActionsOk v.finalize
  exts : ExtsOk (v.params.length + v.content.toList.length + (if v.finalize.isEmpty then 0 else 1))
    v.extensions

/-- The attributes of `<invoke>`. -/
def invokeA (v : Invoke D) : List Attr :=
  litOrExpr "type" "typeexpr" v.type ++ litOrExpr "src" "srcexpr" v.src ++
    idSpecA "id" "idlocation" v.id ++ listA "namelist" (v.namelist.map pL) ++
    (if v.autoforward then [sAttr "autoforward" "true"] else [])

/-- The children of `<invoke>`. -/
def invokeK (v : Invoke D) : List XmlTree :=
  v.params.map paramX ++ v.content.toList.map contentX ++
    (if v.finalize.isEmpty then [] else [el "finalize" [] (actionsX v.finalize)])

omit [LawfulDmCodec D] in
theorem sub_invokeA (v : Invoke D) : aNames (invokeA v) <+
    ["type", "typeexpr", "src", "srcexpr", "id", "idlocation", "namelist", "autoforward"] := by
  simp only [invokeA, aNames_append]
  exact ((((sub_litOrExpr _ _ _).append (sub_litOrExpr _ _ _)).append (sub_idSpecA _ _ _)).append
    (sub_listA _ _)).append (sub_ite _ _ _)

omit [LawfulDmCodec D] in
theorem noNs_invokeA (v : Invoke D) : NoNs (invokeA v) :=
  noNs_append (noNs_append (noNs_append (noNs_append (noNs_litOrExpr _ _ _) (noNs_litOrExpr _ _ _))
    (noNs_idSpecA _ _ _)) (noNs_listA _ _)) (noNs_ite _ _ _)

omit [LawfulDmCodec D] in
theorem invokeK_scx (v : Invoke D) : ∀ k ∈ invokeK v, IsScx k := by
  intro k hk
  simp only [invokeK, List.mem_append] at hk
  rcases hk with (h | h) | h
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; exact isScx_paramX p
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h; exact isScx_contentX c
  · split at h
    · simp at h
    · simp at h; subst h; exact isScx_el _ _ _

set_option linter.unusedSimpArgs false in
theorem invoke_rt (v : Invoke D) (hv : InvokeOk v) (n i : Nat)
    (hc : countList (actionsX v.finalize) ≤ n) : onElem (elabInvoke n) (invokeX v, i) = .ok v := by
  obtain ⟨L, hL, hp⟩ := partsOf_eq i (invokeA v) "" (invokeK v) v.extensions (noNs_invokeA v)
    (invokeK_scx v) (by
      have := hv.exts
      simp only [invokeK, List.length_append, List.length_map]
      split <;> simp_all)
  have hx : invokeX v = node "invoke" (invokeA v) "" (invokeK v) v.extensions := rfl
  rw [hx]
  simp only [node, el, onElem, elabInvoke, hp]
  rw [check_ok _ _ _ _ _ _ _ _ _ (allowed_of_sub (sub_invokeA v)) (fun _ => names_of hL (by
    intro k hk
    simp only [invokeK, List.mem_append] at hk
    rcases hk with (h | h) | h
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h; simp [nameOf_paramX]
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h; simp [nameOf_contentX]
    · split at h
      · simp at h
      · simp at h; subst h; simp [el, nameOf])) (by simp)]
  have hfin : optOne (onElem (elabBlock n)) (named "finalize" L) =
      .ok (if v.finalize.isEmpty then none else some v.finalize) := by
    have hn : (named "finalize" L).map Prod.fst =
        (if v.finalize.isEmpty then [] else [el "finalize" [] (actionsX v.finalize)]) := by
      rw [named_fst, hL]
      simp only [invokeK, List.filter_append, List.filter_map, Function.comp_def, nameOf_paramX,
        nameOf_contentX]
      split <;> simp [filter_ff, el, nameOf, List.filter]
    split at hn
    · simp at hn; rw [hn]; simp_all [optOne]
    · next hne =>
      match named "finalize" L, hn with
      | [(t, j)], hn =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hn
        subst hn
        simp only [optOne, block_rt v.finalize hv.finalize n j hc "finalize", hne]
        rfl
  obtain ⟨type, src, id, namelist, params, content, autoforward, finalize, xs⟩ := v
  have hps := params_rt (named "param" L) params hv.params (by
    rw [named_fst, hL]; simp only [invokeK]
    split <;> simp [List.filter_map, Function.comp_def, nameOf_paramX, nameOf_contentX, filter_tt,
      filter_ff, nameOf_el])
  have hcs := contents_rt (named "content" L) content hv.content (by
    rw [named_fst, hL]; simp only [invokeK]
    split <;> simp [List.filter_map, Function.comp_def, nameOf_paramX, nameOf_contentX, filter_tt,
      filter_ff, nameOf_el])
  rw [litOrExprI_rt _ _ _ _ _ "type" "typeexpr" type (by decide)
      (by simp [invokeA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne, lookup_ite_ne])
      (by simp [invokeA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne, lookup_ite_ne]),
    litOrExprI_rt _ _ _ _ _ "src" "srcexpr" src (by decide)
      (by simp [invokeA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne, lookup_ite_ne])
      (by simp [invokeA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne, lookup_ite_ne]),
    idSpecI_rt _ _ _ _ _ "id" "idlocation" id (by decide)
      (by simp [invokeA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne, lookup_ite_ne])
      (by simp [invokeA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA_ne, lookup_ite_ne]),
    locsI_rt _ _ _ _ _ "namelist" namelist hv.namelist
      (by simp [invokeA, pairs_append, lookup_append, lookup_litOrExpr_ne, lookup_idSpecA_ne,
        lookup_listA, lookup_ite_ne])]
  have haf : (pairs (invokeA ⟨type, src, id, namelist, params, content, autoforward, finalize, xs⟩)).lookup
      "autoforward" = if autoforward then some "true" else none := by
    cases autoforward <;> simp [invokeA, pairs_append, lookup_append, lookup_litOrExpr_ne,
      lookup_idSpecA_ne, lookup_listA_ne, lookup_ite, lookup_sAttr]
  simp only [Parts.get, haf]
  simp only at hfin
  cases autoforward <;> cases finalize <;>
    simp_all [bind, Except.bind, pure, Except.pure] <;> rfl

/-! ## `<initial>` -/

set_option linter.unusedSimpArgs false in
theorem initial_rt (ts : List String) (b : List (Action D)) (xs : List Extension)
    (hts : ∀ t ∈ ts, isToken t = true) (hb : ActionsOk b) (hx : ExtsOk 1 xs) (n i : Nat)
    (hc : countList (actionsX b) ≤ n) :
    onElem (elabInitial n) (node "initial" [] "" [el "transition" (listA "target" ts) (actionsX b)] xs, i) =
      .ok (.elem ts b xs) := by
  obtain ⟨L, hL, hp⟩ := partsOf_eq i [] "" [el "transition" (listA "target" ts) (actionsX b)] xs (by simp)
    (fun k hk => by simp at hk; subst hk; exact isScx_el _ _ _) hx
  have hx : node "initial" [] "" [el "transition" (listA "target" ts) (actionsX b)] xs =
      .elem scxmlNs "initial" ([] ++ extAttrs xs)
        (textKid "" ++ weave 0 [el "transition" (listA "target" ts) (actionsX b)] (extElems xs)) := rfl
  rw [hx]
  simp only [onElem, elabInitial, hp]
  rw [check_ok _ _ _ _ _ _ _ _ _ (by simp) (fun _ => names_of hL (by simp [nameOf_el])) (by simp)]
  match L, hL with
  | [(t, j)], hL =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hL
    subst hL
    obtain ⟨K, hK, hq⟩ := blockParts_eq j (listA "target" ts) (actionsX b) (noNs_listA _ _)
      (fun k hk => (actionsX_elem b hb k hk).1)
    simp only [el, hq]
    rw [check_ok _ _ _ _ _ _ _ _ _ (allowed_of_sub (sub_listA _ _)) (fun h => absurd h (by simp))
      (by simp)]
    have h1 := tokens_listA ts hts
    simp only [List.isEmpty_iff] at h1
    simp [Parts.get, lookup_listA, h1, actions_rt b hb n K hK hc, bind, Except.bind, pure, Except.pure]

/-! ## States -/

/-- An `initial` attribute or `<initial>` child that can be written for a state of kind `k`. -/
def InitialOk (k : Kind) : Option (Initial D) → Prop
  | none => True
  | some (.attr ts) => (∀ t ∈ ts, isToken t = true) ∧ ∀ d, k ≠ .history d
  | some (.elem ts b xs) => (∀ t ∈ ts, isToken t = true) ∧ ActionsOk b ∧ ExtsOk 1 xs

/-- The SCXML children of a state element. -/
def stateK : State D → List XmlTree
  | .mk _ _ ini ts en ex cs ds is dd _ =>
    en.map (fun b => el "onentry" [] (actionsX b)) ++ ex.map (fun b => el "onexit" [] (actionsX b)) ++
      ts.map transitionX ++ initialX ini ++ statesX cs ++ datamodelX ds ++ is.map invokeX ++
      dd.toList.map donedataX

/-- The conditions on a state element itself, its descendant states aside. -/
structure StateHere (s : State D) : Prop where
  id : Txt s.id
  initial : InitialOk s.kind s.initial
  transitions : ∀ t ∈ s.transitions, TransitionOk t
  onentry : ∀ b ∈ s.onentry, ActionsOk b
  onexit : ∀ b ∈ s.onexit, ActionsOk b
  data : ∀ d ∈ s.data, DataOk d
  invokes : ∀ v ∈ s.invokes, InvokeOk v
  donedata : ∀ d ∈ s.donedata, DoneDataOk d
  exts : ExtsOk (stateK s).length s.extensions

mutual
/-- A state that can be written, with its descendants. -/
def StateOk : State D → Prop
  | s@(.mk _ _ _ _ _ _ cs _ _ _ _) => StateHere s ∧ StatesOk cs
/-- States that can be written. -/
def StatesOk : List (State D) → Prop
  | [] => True
  | s :: ss => StateOk s ∧ StatesOk ss
end

omit [LawfulDmCodec D] in
theorem stateX_eq (s : State D) :
    stateX s = node (kindName s.kind) (sAttr "id" s.id :: stateAttrs s.kind s.initial) "" (stateK s)
      s.extensions := by
  cases s; simp [stateX, stateK, State.kind, State.id, State.initial, State.extensions]

omit [LawfulDmCodec D] in
theorem statesX_eq (cs : List (State D)) : statesX cs = cs.map stateX := by
  induction cs with
  | nil => simp [statesX]
  | cons c cs ih => simp [statesX, ih]

theorem nameOf_node (n : String) (A : List Attr) (T : String) (K : List XmlTree) (xs : List Extension) :
    nameOf (node n A T K xs) = n := rfl

omit [LawfulDmCodec D] in
theorem nameOf_stateX (s : State D) : nameOf (stateX s) = kindName s.kind := by
  rw [stateX_eq]; rfl

theorem kindName_mem (k : Kind) : stateNames.contains (kindName k) = true := by
  cases k <;> rfl

theorem kindName_beq (k : Kind) (n : String) (h : n ∉ stateNames) : (kindName k == n) = false := by
  have := kindName_mem k
  cases k <;> simp_all [kindName, stateNames] <;> intro h' <;> simp_all

omit [LawfulDmCodec D] in
theorem filter_datamodelX (ds : List (DataDecl D)) (q : XmlTree → Bool) :
    (datamodelX ds).filter (fun t => q t) = if q (el "datamodel" [] (ds.map dataX)) then datamodelX ds
      else [] := by
  unfold datamodelX; split <;> split <;> simp_all [List.filter]

theorem count_le_weave (i : Nat) (K : List XmlTree) (E : List (Nat × XmlTree)) :
    countList K ≤ countList (weave i K E) := by
  induction K generalizing i E with
  | nil => simp [countList]
  | cons k K ih =>
    rw [weave]
    simp only [countList_append, countList]
    have := ih (i + 1) (E.dropWhile (·.1 ≤ i))
    omega

theorem count_node (n : String) (A : List Attr) (T : String) (K : List XmlTree) (xs : List Extension) :
    countList K < count (node n A T K xs) := by
  simp only [node, count_el, countList_append]
  have := count_le_weave 0 K (extElems xs)
  omega

omit [LawfulDmCodec D] in
theorem filter_initialX (ini : Option (Initial D)) (q : String → Bool) :
    (initialX ini).filter (fun t => q (nameOf t)) = if q "initial" then initialX ini else [] := by
  rcases ini with _ | (_ | ⟨_, _, _⟩) <;> simp [initialX, nameOf_node, List.filter] <;> split <;> simp_all

omit [LawfulDmCodec D] in
theorem filter_datamodelX' (ds : List (DataDecl D)) (q : String → Bool) :
    (datamodelX ds).filter (fun t => q (nameOf t)) = if q "datamodel" then datamodelX ds else [] := by
  rw [filter_datamodelX]; rfl

omit [LawfulDmCodec D] in
theorem filter_statesX (cs : List (State D)) (q : String → Bool) (h : ∀ k : Kind, q (kindName k) = false) :
    (statesX cs).filter (fun t => q (nameOf t)) = [] := by
  rw [statesX_eq, List.filter_map]; simp [Function.comp_def, nameOf_stateX, h, filter_ff]

omit [LawfulDmCodec D] in
theorem filter_statesX_all (cs : List (State D)) :
    (statesX cs).filter (fun t => stateNames.contains (nameOf t)) = statesX cs := by
  rw [statesX_eq, List.filter_map, List.filter_eq_self.2]
  intro c _; simp only [Function.comp, nameOf_stateX, kindName_mem]

omit [LawfulDmCodec D] in
theorem nameOf_transitionX (t : Transition D) : nameOf (transitionX t) = "transition" := rfl
omit [LawfulDmCodec D] in
theorem nameOf_invokeX (v : Invoke D) : nameOf (invokeX v) = "invoke" := rfl
omit [LawfulDmCodec D] in
theorem nameOf_donedataX (d : DoneData D) : nameOf (donedataX d) = "donedata" := rfl

theorem kindName_beq' (n : String) (h : n ∉ stateNames) : ∀ k : Kind, (kindName k == n) = false :=
  fun k => kindName_beq k n h

omit [LawfulDmCodec D] in
theorem stateK_scx (s : State D) : ∀ t ∈ stateK s, IsScx t := by
  obtain ⟨id, k, ini, ts, en, ex, cs, ds, is, dd, xs⟩ := s
  intro t ht
  simp only [stateK, List.mem_append, List.mem_map, statesX_eq] at ht
  rcases ht with ((((((⟨b, -, rfl⟩ | ⟨b, -, rfl⟩) | ⟨t', -, rfl⟩) | ht) | ⟨c, -, rfl⟩) | ht) |
    ⟨v, -, rfl⟩) | ⟨d, hd, rfl⟩
  · exact isScx_el _ _ _
  · exact isScx_el _ _ _
  · exact isScx_el _ _ _
  · rcases ini with _ | (_ | ⟨_, _, _⟩) <;> simp [initialX] at ht; subst ht; exact isScx_el _ _ _
  · rw [stateX_eq]; exact isScx_el _ _ _
  · unfold datamodelX at ht; split at ht
    · simp at ht
    · simp at ht; subst ht; exact isScx_el _ _ _
  · exact isScx_el _ _ _
  · exact isScx_el _ _ _

omit [LawfulDmCodec D] in
/-- The kids filter used by the state lemma. -/
theorem stateK_filter (id : String) (k : Kind) (ini : Option (Initial D)) (ts : List (Transition D))
    (en ex : List (Block D)) (cs : List (State D)) (ds : List (DataDecl D)) (is : List (Invoke D))
    (dd : Option (DoneData D)) (xs : List Extension) :
    let K := stateK (.mk id k ini ts en ex cs ds is dd xs)
    K.filter (fun t => nameOf t == "transition") = ts.map transitionX ∧
    K.filter (fun t => nameOf t == "onentry") = en.map (fun b => el "onentry" [] (actionsX b)) ∧
    K.filter (fun t => nameOf t == "onexit") = ex.map (fun b => el "onexit" [] (actionsX b)) ∧
    K.filter (fun t => nameOf t == "initial") = initialX ini ∧
    K.filter (fun t => stateNames.contains (nameOf t)) = statesX cs ∧
    K.filter (fun t => nameOf t == "datamodel") = datamodelX ds ∧
    K.filter (fun t => nameOf t == "invoke") = is.map invokeX ∧
    K.filter (fun t => nameOf t == "donedata") = dd.toList.map donedataX := by
  simp only [stateK, List.filter_append, List.filter_map, Function.comp_def, nameOf_el,
    nameOf_transitionX, nameOf_invokeX, nameOf_donedataX,
    filter_initialX ini (fun n => n == "transition"), filter_initialX ini (fun n => n == "onentry"),
    filter_initialX ini (fun n => n == "onexit"), filter_initialX ini (fun n => n == "initial"),
    filter_initialX ini (fun n => stateNames.contains n), filter_initialX ini (fun n => n == "datamodel"),
    filter_initialX ini (fun n => n == "invoke"), filter_initialX ini (fun n => n == "donedata"),
    filter_datamodelX' ds (fun n => n == "transition"), filter_datamodelX' ds (fun n => n == "onentry"),
    filter_datamodelX' ds (fun n => n == "onexit"), filter_datamodelX' ds (fun n => n == "initial"),
    filter_datamodelX' ds (fun n => stateNames.contains n), filter_datamodelX' ds (fun n => n == "datamodel"),
    filter_datamodelX' ds (fun n => n == "invoke"), filter_datamodelX' ds (fun n => n == "donedata"),
    filter_statesX cs (fun n => n == "transition") (kindName_beq' _ (by decide)),
    filter_statesX cs (fun n => n == "onentry") (kindName_beq' _ (by decide)),
    filter_statesX cs (fun n => n == "onexit") (kindName_beq' _ (by decide)),
    filter_statesX cs (fun n => n == "initial") (kindName_beq' _ (by decide)),
    filter_statesX cs (fun n => n == "datamodel") (kindName_beq' _ (by decide)),
    filter_statesX cs (fun n => n == "invoke") (kindName_beq' _ (by decide)),
    filter_statesX cs (fun n => n == "donedata") (kindName_beq' _ (by decide)),
    filter_statesX_all]
  simp [filter_tt, filter_ff, stateNames]

set_option linter.unusedSimpArgs false in
theorem state_body (ids : List String) (sid : String) (k : Kind) (ini : Option (Initial D))
    (ts : List (Transition D)) (en ex : List (Block D)) (cs : List (State D)) (ds : List (DataDecl D))
    (is : List (Invoke D)) (dd : Option (DoneData D)) (xs : List Extension)
    (h : StateHere (.mk sid k ini ts en ex cs ds is dd xs)) (n i : Nat)
    (hc : countList (stateK (.mk sid k ini ts en ex cs ds is dd xs)) ≤ n)
    (hcs : ∀ L : List (XmlTree × Nat), L.map Prod.fst = statesX cs → L.mapM (elabState ids n) = .ok cs) :
    elabState ids (n + 1) (stateX (.mk sid k ini ts en ex cs ds is dd xs), i) =
      .ok (.mk sid k ini ts en ex cs ds is dd xs) := by
  have hA : NoNs (sAttr "id" sid :: stateAttrs k ini) := by
    cases k <;> rcases ini with _ | (_ | ⟨_, _, _⟩) <;> simp [NoNs, stateAttrs, sAttr]
  obtain ⟨L, hL, hp⟩ := partsOf_eq i (sAttr "id" sid :: stateAttrs k ini) "" _ xs hA
    (stateK_scx _) h.exts
  obtain ⟨fT, fEn, fEx, fIn, fCh, fD, fI, fDD⟩ := stateK_filter sid k ini ts en ex cs ds is dd xs
  have hmem : ∀ t ∈ stateK (D := D) (.mk sid k ini ts en ex cs ds is dd xs), count t ≤ n :=
    fun t ht => Nat.le_trans (count_le_of_mem ht) hc
  have mK : ∀ t, t ∈ stateK (D := D) (.mk sid k ini ts en ex cs ds is dd xs) ↔
      t ∈ en.map (fun b => el "onentry" [] (actionsX b)) ∨ t ∈ ex.map (fun b => el "onexit" [] (actionsX b)) ∨
      t ∈ ts.map transitionX ∨ t ∈ initialX ini ∨ t ∈ statesX cs ∨ t ∈ datamodelX ds ∨
      t ∈ is.map invokeX ∨ t ∈ dd.toList.map donedataX := by
    intro t; simp only [stateK, List.mem_append, or_assoc]
  have hT : (named "transition" L).mapM (onElem (elabTransition n)) = .ok ts := by
    have := mapM_fst (named "transition" L) ts transitionX (onElem (elabTransition n)) _root_.id
      (by rw [named_fst, hL, fT]) (fun t ht j => transition_rt t (h.transitions t ht) n j (by
        have h1 := hmem _ ((mK _).2 (Or.inr (Or.inr (Or.inl (List.mem_map_of_mem ht)))))
        have h2 := count_node "transition" (transA t) "" (actionsX t.body) t.extensions
        have h3 : transitionX t = node "transition" (transA t) "" (actionsX t.body) t.extensions := rfl
        rw [← h3] at h2; omega))
    simpa using this
  have hEn : (named "onentry" L).mapM (onElem (elabBlock n)) = .ok en := by
    have := mapM_fst (named "onentry" L) en (fun b => el "onentry" [] (actionsX b)) (onElem (elabBlock n)) _root_.id
      (by rw [named_fst, hL, fEn]) (fun b hb j => block_rt b (h.onentry b hb) n j (by
        have h1 := hmem _ ((mK _).2 (Or.inl (List.mem_map_of_mem (f := fun b => el "onentry" [] (actionsX b)) hb)))
        rw [count_el] at h1; omega) "onentry")
    simpa using this
  have hEx : (named "onexit" L).mapM (onElem (elabBlock n)) = .ok ex := by
    have := mapM_fst (named "onexit" L) ex (fun b => el "onexit" [] (actionsX b)) (onElem (elabBlock n)) _root_.id
      (by rw [named_fst, hL, fEx]) (fun b hb j => block_rt b (h.onexit b hb) n j (by
        have h1 := hmem _ ((mK _).2 (Or.inr (Or.inl (List.mem_map_of_mem (f := fun b => el "onexit" [] (actionsX b)) hb))))
        rw [count_el] at h1; omega) "onexit")
    simpa using this
  have hCh : (L.filter fun k => stateNames.contains (nameOf k.1)).mapM (elabState ids n) = .ok cs :=
    hcs _ (by rw [filter_fst (fun t => stateNames.contains (nameOf t)) L, hL, fCh])
  have hD : elabDatamodel (named "datamodel" L) = .ok ds :=
    datamodel_rt ds h.data _ (by rw [named_fst, hL, fD])
  have hI : (named "invoke" L).mapM (onElem (elabInvoke n)) = .ok is := by
    have := mapM_fst (named "invoke" L) is invokeX (onElem (elabInvoke n)) _root_.id
      (by rw [named_fst, hL, fI]) (fun v hv j => invoke_rt v (h.invokes v hv) n j (by
        have h1 := hmem _ ((mK _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (List.mem_map_of_mem hv)))))))))
        have h2 := count_node "invoke" (invokeA v) "" (invokeK v) v.extensions
        have h3 : invokeX v = node "invoke" (invokeA v) "" (invokeK v) v.extensions := rfl
        rw [← h3] at h2
        by_cases hf : v.finalize.isEmpty
        · simp at hf; simp [hf, actionsX, countList]
        · have h4 : el "finalize" [] (actionsX v.finalize) ∈ invokeK v := by simp [invokeK, hf]
          have h5 := count_le_of_mem h4
          rw [count_el] at h5; omega))
    simpa using this
  have hDD : optOne (onElem elabDoneData) (named "donedata" L) = .ok dd := by
    have := optOne_fst (named "donedata" L) dd donedataX (onElem elabDoneData) _root_.id
      (by rw [named_fst, hL, fDD]) (fun d hd j => donedata_rt d (h.donedata d hd) j)
    simpa using this
  have hIn : optOne (onElem (elabInitial n)) (named "initial" L) =
      .ok (match ini with | some (.elem a b c) => some (.elem a b c) | _ => none) := by
    have hn : (named "initial" L).map Prod.fst = initialX ini := by rw [named_fst, hL, fIn]
    have hini := h.initial
    simp only [State.kind, State.initial] at hini
    rcases ini with _ | (a | ⟨a, b, c⟩)
    · simp [initialX] at hn; rw [hn]; rfl
    · simp [initialX] at hn; rw [hn]; rfl
    · match named "initial" L, hn with
      | [(t, j)], hn =>
        simp only [initialX, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hn
        subst hn
        have h1 := hmem (node "initial" [] "" [el "transition" (listA "target" a) (actionsX b)] c)
          ((mK _).2 (Or.inr (Or.inr (Or.inr (Or.inl (by simp [initialX]))))))
        have h2 := count_node "initial" [] "" [el "transition" (listA "target" a) (actionsX b)] c
        simp only [countList, count_el] at h2
        simp only [optOne, initial_rt a b c hini.1 hini.2.1 hini.2.2 n j (by omega)]
        rfl
  have hid : (pairs (sAttr "id" sid :: stateAttrs k ini)).lookup "id" = some sid := by
    simp [pairs_cons, sAttr, List.lookup]
  have hkids : ∀ t ∈ L, nameOf t.1 ∈
      ["onentry", "onexit", "transition", "initial", "datamodel", "invoke", "donedata"] ++ stateNames :=
    names_of hL (by
      intro t ht
      rcases (mK t).1 ht with h | h | h | h | h | h | h | h
      · obtain ⟨b, -, rfl⟩ := List.mem_map.1 h; simp [nameOf_el]
      · obtain ⟨b, -, rfl⟩ := List.mem_map.1 h; simp [nameOf_el]
      · obtain ⟨u, -, rfl⟩ := List.mem_map.1 h; simp [nameOf_transitionX]
      · rcases ini with _ | (_ | ⟨_, _, _⟩) <;> simp [initialX] at h; subst h; simp [nameOf_node]
      · rw [statesX_eq] at h; obtain ⟨c, -, rfl⟩ := List.mem_map.1 h
        have := kindName_mem c.kind
        rw [nameOf_stateX]; simp only [List.contains_iff_mem] at this
        exact List.mem_append_right _ this
      · unfold datamodelX at h; split at h
        · simp at h
        · simp at h; subst h; simp [nameOf_el]
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 h; simp [nameOf_invokeX]
      · obtain ⟨d, -, rfl⟩ := List.mem_map.1 h; simp [nameOf_donedataX])
  have hini := h.initial
  simp only [State.kind, State.initial] at hini
  have htok : ∀ a, ini = some (.attr a) → tokens (unwords a) = a := by
    intro a ha; subst ha; exact tokens_unwords a hini.1
  rw [stateX_eq]
  simp only [State.kind, State.id, State.initial, State.extensions]
  rcases k with _ | _ | _ | deep <;> rcases ini with _ | (a | ⟨a, b, c⟩)
  case history.some.attr => exact absurd rfl (hini.2 deep)
  all_goals
    simp only [node, el, elabState, hp, kindName, kindOf]
    rw [check_ok _ _ _ _ _ _ _ _ _ (by simp [stateAttrs, sAttr]) (fun _ => hkids) (by simp)]
  all_goals
    simp only [hT, hEn, hEx, hCh, hD, hI, hDD, hIn]
    simp [htok, Parts.get, hid, stateAttrs, pairs_cons, pairs_nil,
      sAttr, List.lookup, bind, Except.bind, pure, Except.pure]
  all_goals cases deep <;> rfl

omit [LawfulDmCodec D] in
theorem countList_statesX_le (s : State D) : countList (statesX s.children) ≤ countList (stateK s) := by
  cases s; simp [stateK, countList_append, State.children]; omega

set_option linter.unusedSectionVars false in
mutual
theorem state_rt : (s : State D) → StateOk s → ∀ ids n i, count (stateX s) ≤ n →
    elabState ids n (stateX s, i) = .ok s
  | s, _, ids, 0, i, hc => by
    have := count_node (kindName s.kind) (sAttr "id" s.id :: stateAttrs s.kind s.initial) "" (stateK s)
      s.extensions
    rw [← stateX_eq] at this; omega
  | .mk sid k ini ts en ex cs ds is dd xs, h, ids, n + 1, i, hc => by
    simp only [StateOk] at h
    obtain ⟨hh, hcs⟩ := h
    have h1 := count_node (kindName k) (sAttr "id" sid :: stateAttrs k ini) "" (stateK (.mk sid k ini ts en ex cs ds is dd xs)) xs
    have h2 := stateX_eq (D := D) (.mk sid k ini ts en ex cs ds is dd xs)
    simp only [State.kind, State.id, State.initial, State.extensions] at h2
    rw [← h2] at h1
    have h3 := countList_statesX_le (D := D) (.mk sid k ini ts en ex cs ds is dd xs)
    simp only [State.children] at h3
    exact state_body ids sid k ini ts en ex cs ds is dd xs hh n i (by omega)
      (fun L hL => states_rt cs hcs ids n L hL (by omega))
theorem states_rt : (cs : List (State D)) → StatesOk cs → ∀ ids n (L : List (XmlTree × Nat)),
    L.map Prod.fst = statesX cs → countList (statesX cs) ≤ n → L.mapM (elabState ids n) = .ok cs
  | [], _, ids, n, L, hL, _ => by simp [statesX] at hL; subst hL; rfl
  | c :: cs, h, ids, n, L, hL, hc => by
    obtain ⟨hc1, hcs⟩ := h
    simp only [statesX] at hL hc
    match L, hL with
    | (t, j) :: L, hL =>
      simp only [List.map_cons, List.cons.injEq] at hL
      obtain ⟨rfl, hL⟩ := hL
      simp only [countList] at hc
      simp [List.mapM_cons, state_rt c hc1 ids n j (by omega), states_rt cs hcs ids n L hL (by omega),
        bind, Except.bind, pure, Except.pure]
end

/-! ## The `<scxml>` element -/

theorem partsOf_gen (i : Nat) (A : List Attr) (P H : List (String × String)) (T : String)
    (K : List XmlTree) (xs : List Extension) (hS : splitAttrs A = (P, H, [])) (hK : ∀ k ∈ K, IsScx k)
    (hx : ExtsOk K.length xs) :
    ∃ L, L.map Prod.fst = K ∧
      partsOf i (A ++ extAttrs xs) (textKid T ++ weave 0 K (extElems xs)) = ⟨P, H, L, T, xs⟩ := by
  obtain ⟨L, hL, hp⟩ := partsOf_eq i [] T K xs (by simp) hK hx
  refine ⟨L, hL, ?_⟩
  simp only [partsOf, List.nil_append, Parts.mk.injEq] at hp ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  simp only [pairs, List.map_nil] at h1
  simp only [splitAttrs_append, hS, h1, h2, h3, h4, List.append_nil, List.nil_append, true_and]
  simpa [splitAttrs_append, hS] using h5

/-- The SCXML children of `<scxml>`. -/
def chartK (c : Chart D) : List XmlTree :=
  datamodelX c.data ++ (c.script.toList.map fun e => el "script" [] (textKid (pE e))) ++
    statesX c.states

/-- The no-namespace attributes of `<scxml>`. -/
def chartA (c : Chart D) : List Attr :=
  [sAttr "version" "1.0"] ++ optA "name" c.name ++ listA "initial" c.initial ++
    [sAttr "datamodel" (DmCodec.name D),
     sAttr "binding" (bindingName c.binding)]

/-- Conditions under which a chart can be written as SCXML. -/
structure Exportable (c : Chart D) : Prop where
  name : ∀ s ∈ c.name, Txt s
  initial : ∀ s ∈ c.initial, isToken s = true
  variant : c.variant = .prose ∨ c.variant = .appendixD
  data : ∀ d ∈ c.data, DataOk d
  script : ∀ e ∈ c.script, Txt (pE e)
  states : StatesOk c.states
  exts : ExtsOk (chartK c).length c.extensions
  dmName : Txt (DmCodec.name D)

omit [LawfulDmCodec D] in
theorem exportChart_eq (c : Chart D) :
    exportChart c = node "scxml" (chartA c ++ [⟨harelNs, "variant", variantName c.variant⟩]) "" (chartK c)
      c.extensions := by
  simp [exportChart, chartA, chartK]

omit [LawfulDmCodec D] in
theorem noNs_chartA (c : Chart D) : NoNs (chartA c) :=
  noNs_append (noNs_append (noNs_append (noNs_sAttr _ _) (noNs_optA _ _)) (noNs_listA _ _))
    (by simp [NoNs, sAttr])

omit [LawfulDmCodec D] in
theorem sub_chartA (c : Chart D) : aNames (chartA c) <+ ["version", "name", "initial", "datamodel", "binding"] := by
  simp only [chartA, aNames_append]
  exact (((sub_sAttr _ _).append (sub_optA _ _)).append (sub_listA _ _)).append (by simp [aNames, sAttr])

omit [LawfulDmCodec D] in
theorem chartK_scx (c : Chart D) : ∀ k ∈ chartK c, IsScx k := by
  intro k hk
  simp only [chartK, List.mem_append, List.mem_map, statesX_eq] at hk
  rcases hk with (hk | ⟨e, -, rfl⟩) | ⟨s, -, rfl⟩
  · unfold datamodelX at hk; split at hk
    · simp at hk
    · simp at hk; subst hk; exact isScx_el _ _ _
  · exact isScx_el _ _ _
  · rw [stateX_eq]; exact isScx_el _ _ _

set_option linter.unusedSimpArgs false in
theorem script_rt (e : D.Expr) (i : Nat) :
    onElem (fun i attrs kids => do
      let q := partsOf i attrs kids
      q.check i [] [] (text := true)
      if !q.exts.isEmpty then err i "foreign markup is not allowed in <script>"
      else pe i q.text) (el "script" [] (textKid (pE e)), i) = .ok e := by
  obtain ⟨L, hL, hp⟩ := partsOf_plain i [] (pE e) [] (by simp) (by simp)
  simp only [List.append_nil] at hp
  simp only [el, onElem, hp]
  rw [check_ok _ _ _ _ _ _ _ _ _ (by simp) (fun _ => names_of hL (by simp)) (by simp)]
  simp [pe_print, bind, Except.bind, pure, Except.pure]

theorem variantOf_name (v : Variant) (h : v = .prose ∨ v = .appendixD) :
    variantOf 0 (some (variantName v)) = .ok v := by
  rcases h with rfl | rfl
  · have : (Variant.prose = Variant.appendixD) = False := by simp; decide
    simp [variantName, this]; rfl
  · simp [variantName]; rfl

set_option linter.unusedSimpArgs false in
/-- Importing the tree a chart is exported as returns the chart. -/
-- @tg: implements:: [[openspec:scxml-format#SCXML Round Trip]]
theorem elab_print (c : Chart D) (h : Exportable c) : «elab» (exportChart c) = .ok c := by
  have hv : splitAttrs (chartA c ++ [⟨harelNs, "variant", variantName c.variant⟩]) =
      (pairs (chartA c), [("variant", variantName c.variant)], []) := by
    rw [splitAttrs_append, splitAttrs_scx _ (noNs_chartA c)]; simp [splitAttrs, harelNs]
  obtain ⟨L, hL, hp⟩ := partsOf_gen 0 _ _ _ "" (chartK c) c.extensions hv (chartK_scx c) h.exts
  have hcount : countList (chartK c) < count (exportChart c) := by
    rw [exportChart_eq]; exact count_node _ _ _ _ _
  have hst : (L.filter fun k => stateNames.contains (nameOf k.1)).mapM
      (elabState (idsOf (exportChart c)) (count (exportChart c) + 1)) = .ok c.states := by
    apply states_rt c.states h.states _ _ _
    · rw [filter_fst (fun t => stateNames.contains (nameOf t)) L, hL]
      simp only [chartK, List.filter_append, filter_datamodelX' c.data (fun n => stateNames.contains n),
        List.filter_map, Function.comp_def, nameOf_el, filter_statesX_all]
      simp [stateNames, filter_ff]
    · have : countList (statesX c.states) ≤ countList (chartK c) := by
        simp only [chartK, countList_append]; omega
      omega
  have hdm : elabDatamodel (named "datamodel" L) = .ok c.data := by
    apply datamodel_rt c.data h.data
    rw [named_fst, hL]
    simp only [chartK, List.filter_append, filter_datamodelX' c.data (fun n => n == "datamodel"),
      List.filter_map, Function.comp_def, nameOf_el,
      filter_statesX c.states (fun n => n == "datamodel") (kindName_beq' _ (by decide))]
    simp [filter_ff]
  have hsn : (named "script" L).map Prod.fst = c.script.toList.map fun e => el "script" [] (textKid (pE e)) := by
    rw [named_fst, hL]
    simp only [chartK, List.filter_append, filter_datamodelX' c.data (fun n => n == "script"),
      List.filter_map, Function.comp_def, nameOf_el,
      filter_statesX c.states (fun n => n == "script") (kindName_beq' _ (by decide))]
    simp [filter_tt]
  unfold «elab»
  generalize count (exportChart c) + 1 = n at hst
  generalize hi : idsOf (exportChart c) = ids at hst
  rw [exportChart_eq] at hi ⊢
  simp only [elabChart]
  rw [hi]
  simp only [node, el, hp]
  have hkids : ∀ t ∈ L, nameOf t.1 ∈ ["datamodel", "script"] ++ stateNames := names_of hL (by
    intro t ht
    simp only [chartK, List.mem_append, List.mem_map, statesX_eq] at ht
    rcases ht with (ht | ⟨e, -, rfl⟩) | ⟨s, -, rfl⟩
    · unfold datamodelX at ht; split at ht
      · simp at ht
      · simp at ht; subst ht; simp [nameOf_el]
    · simp [nameOf_el]
    · have := kindName_mem s.kind
      rw [nameOf_stateX]; simp only [List.contains_iff_mem] at this
      exact List.mem_append_right _ this)
  simp only [bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.any_cons,
    List.any_nil, show ("variant" != "variant") = false from rfl]
  rw [check_ok _ _ _ _ _ _ _ _ _ (allowed_of_sub (sub_chartA c)) (fun _ => hkids) (by simp)]
  rw [optOne_fst (named "script" L) c.script (fun e => el "script" [] (textKid (pE e))) _ _root_.id hsn
    (fun e _ i => script_rt e i)]
  have hdmn : (pairs (chartA c)).lookup "datamodel" = some (DmCodec.name D) := by
    simp [chartA, pairs_append, lookup_append, lookup_optA, lookup_listA, pairs_cons, pairs_nil, sAttr, List.lookup]
  have hb : (pairs (chartA c)).lookup "binding" = some (bindingName c.binding) := by
    simp [chartA, pairs_append, lookup_append, lookup_optA, lookup_listA, pairs_cons, pairs_nil, sAttr, List.lookup]
  have hnm : (pairs (chartA c)).lookup "name" = c.name := by
    simp [chartA, pairs_append, lookup_append, lookup_optA, lookup_listA, pairs_cons, pairs_nil, sAttr, List.lookup]
  have hin : (pairs (chartA c)).lookup "initial" =
      (if c.initial.isEmpty then none else some (unwords c.initial)) := by
    simp [chartA, pairs_append, lookup_append, lookup_optA, lookup_listA, pairs_cons, pairs_nil, sAttr, List.lookup]
  have htok := tokens_listA c.initial h.initial
  rw [← hin] at htok
  have hvar := variantOf_name c.variant h.variant
  simp only [Parts.get, hdmn, hb, hnm, htok, hdm, hst, List.lookup, show ("variant" == "variant") = true from rfl,
    hvar]
  obtain ⟨name, initial, binding, variant, data, script, states, xs⟩ := c
  cases binding <;> simp [bindingName, bind, Except.bind, pure, Except.pure, Option.any] <;> rfl

/-! ## Well-formed output -/

/-- An element that is well-formed XML. -/
def Good (t : XmlTree) : Prop := IsElem t ∧ Harel.Xml.WFNode t

theorem wfList_iff (K : List XmlTree) : Harel.Xml.WFList K ↔ ∀ k ∈ K, Harel.Xml.WFNode k := by
  induction K with
  | nil => simp [Harel.Xml.WFList]
  | cons k K ih => simp [Harel.Xml.WFList, ih]

theorem nodup_map_inj {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b) (l : List α)
    (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun b hb he => h.1 (hf _ _ he ▸ hb), ih h.2⟩

theorem mem_weave {t : XmlTree} (i : Nat) (K : List XmlTree) (E : List (Nat × XmlTree))
    (h : t ∈ weave i K E) : t ∈ K ∨ t ∈ E.map Prod.snd := by
  induction K generalizing i E with
  | nil =>
    rw [weave] at h
    simp only [List.mem_append, List.mem_map] at h
    rcases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact Or.inr (List.mem_map_of_mem ((List.takeWhile_prefix _).subset hx))
    · exact Or.inr (List.mem_map_of_mem ((List.dropWhile_suffix _).subset hx))
  | cons k K ih =>
    rw [weave] at h
    simp only [List.mem_append, List.mem_map, List.mem_cons] at h
    rcases h with ⟨x, hx, rfl⟩ | rfl | h
    · exact Or.inr (List.mem_map_of_mem ((List.takeWhile_prefix _).subset hx))
    · exact Or.inl (by simp)
    · rcases ih (i + 1) _ h with h | h
      · exact Or.inl (by simp [h])
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
        exact Or.inr (List.mem_map_of_mem ((List.dropWhile_suffix _).subset hx))

theorem textsNormal_elems (W : List XmlTree) (h : ∀ t ∈ W, IsElem t) : Harel.Xml.textsNormal W = true := by
  induction W with
  | nil => rfl
  | cons t W ih =>
    obtain ⟨ns, name, attrs, kids, rfl⟩ := h t (by simp)
    simp [Harel.Xml.textsNormal, ih (fun u hu => h u (by simp [hu]))]

theorem textsNormal_textKid (T : String) (W : List XmlTree) (h : ∀ t ∈ W, IsElem t) :
    Harel.Xml.textsNormal (textKid T ++ W) = true := by
  unfold textKid
  split
  · simpa using textsNormal_elems W h
  · next hT =>
    have hW := textsNormal_elems W h
    cases W with
    | nil => simp_all [Harel.Xml.textsNormal]
    | cons w W =>
      obtain ⟨ns, name, attrs, kids, rfl⟩ := h w (by simp)
      simp_all [Harel.Xml.textsNormal]

theorem extAttrs_mem {a : Attr} {as : List Extension} (h : a ∈ extAttrs as) :
    ∃ x ∈ as, ∃ v, x.value = .attr v ∧ a = ⟨x.ns, x.name, v⟩ := by
  obtain ⟨x, hx, he⟩ := List.mem_filterMap.1 h
  refine ⟨x, hx, ?_⟩
  revert he
  cases x.value with
  | attr v => intro he; simp at he; exact ⟨v, rfl, he.symm⟩
  | elem n => intro he; simp at he

/-- A node is well-formed when its name, attributes, text and children are. -/
theorem good_node (name : String) (A : List Attr) (T : String) (K : List XmlTree) (xs : List Extension)
    (m : Nat) (hname : Harel.Xml.isNCName name = true)
    (hA : ∀ a ∈ A, Harel.Xml.attrOk a = true ∧ (a.ns = "" ∨ a.ns = harelNs))
    (hkeys : (Harel.Xml.attrKeys A).Nodup) (hT : Txt T) (hK : ∀ k ∈ K, Good k) (hx : ExtsOk m xs) :
    Good (node name A T K xs) := by
  obtain ⟨as, es, rfl, has, hes, -, hnd⟩ := hx
  have hel : ∀ y ∈ (extElems es).map Prod.snd, Good y := by
    rw [extElems_eq es hes, List.map_map]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨attrs, kids, hv, -, -, hwf⟩ := hes x hx
    simp only [Function.comp, hv]
    exact ⟨⟨_, _, _, _, rfl⟩, hwf⟩
  have hW : ∀ t ∈ weave 0 K (extElems es), Good t := by
    intro t ht
    rcases mem_weave 0 K _ ht with h | h
    · exact hK t h
    · exact hel t h
  simp only [node, el, extAttrs_append, extAttrs_elems es hes, extElems_append, extElems_attrs as has,
    List.append_nil, List.nil_append]
  refine ⟨⟨_, _, _, _, rfl⟩, ?_⟩
  simp only [Harel.Xml.WFNode]
  refine ⟨hname, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (hA a ha).1
    · obtain ⟨x, hx, v, hv, rfl⟩ := extAttrs_mem ha
      obtain ⟨v', hv', -, -, -, hok⟩ := has x hx
      rw [hv] at hv'; cases hv'; exact hok
  · simp only [Harel.Xml.attrKeys, List.map_append] at hnd ⊢
    rw [List.nodup_append]
    refine ⟨hkeys, hnd, ?_⟩
    intro k1 hk1 k2 hk2 he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk1
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hk2
    obtain ⟨x, hx, v, hv, rfl⟩ := extAttrs_mem hb
    obtain ⟨v', -, -, h1, h2, -⟩ := has x hx
    simp only [Prod.mk.injEq] at he
    rcases (hA a ha).2 with h | h
    · exact h1 (he.1 ▸ h)
    · exact h2 (he.1 ▸ h)
  · exact textsNormal_textKid T _ (fun t ht => (hW t ht).1)
  · rw [wfList_iff]
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · unfold textKid at ht; split at ht
      · simp at ht
      · simp at ht; subst ht; exact hT
    · exact (hW t ht).2

/-- Attributes with no namespace, distinct names from `N` and XML text values are well-formed. -/
theorem attrs_good (A : List Attr) (N : List String) (hA : NoNs A) (hS : aNames A <+ N)
    (hN : (∀ n ∈ N, Harel.Xml.isNCName n = true ∧ n ≠ "xmlns") ∧ N.Nodup) (hV : ∀ a ∈ A, Txt a.value) :
    (∀ a ∈ A, Harel.Xml.attrOk a = true ∧ (a.ns = "" ∨ a.ns = harelNs)) ∧
      (Harel.Xml.attrKeys A).Nodup := by
  refine ⟨fun a ha => ?_, ?_⟩
  · have hn := hN.1 a.name (allowed_of_sub hS a ha)
    have hns := hA a ha
    refine ⟨?_, Or.inl hns⟩
    simp only [Harel.Xml.attrOk, hns, hn.1, hV a ha, Bool.and_true, Bool.true_and, beq_self_eq_true,
      Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true]
    refine ⟨⟨by decide, by decide⟩, ?_⟩
    simp [hn.2]
  · have hk : Harel.Xml.attrKeys A = (aNames A).map (fun n => ("", n)) := by
      simp only [Harel.Xml.attrKeys, aNames, List.map_map]
      apply List.map_congr_left
      intro a ha; simp [hA a ha]
    rw [hk]
    exact nodup_map_inj _ (fun a b h => by simpa using h) _ (hN.2.sublist hS)

theorem good_nodeN (name : String) (N : List String) (A : List Attr) (T : String) (K : List XmlTree)
    (xs : List Extension) (m : Nat) (hname : Harel.Xml.isNCName name = true)
    (hN : (∀ n ∈ N, Harel.Xml.isNCName n = true ∧ n ≠ "xmlns") ∧ N.Nodup)
    (hA : NoNs A) (hS : aNames A <+ N) (hV : ∀ a ∈ A, Txt a.value) (hT : Txt T)
    (hK : ∀ k ∈ K, Good k) (hx : ExtsOk m xs) : Good (node name A T K xs) := by
  obtain ⟨h1, h2⟩ := attrs_good A N hA hS hN hV
  exact good_node name A T K xs m hname h1 h2 hT hK hx

theorem good_el (name : String) (N : List String) (A : List Attr) (K : List XmlTree)
    (hname : Harel.Xml.isNCName name = true)
    (hN : (∀ n ∈ N, Harel.Xml.isNCName n = true ∧ n ≠ "xmlns") ∧ N.Nodup)
    (hA : NoNs A) (hS : aNames A <+ N) (hV : ∀ a ∈ A, Txt a.value) (hK : ∀ k ∈ K, Good k) :
    Good (el name A K) := by
  have := good_nodeN name N A "" K [] 0 hname hN hA hS hV (by decide) hK (extsOk_nil 0)
  simpa [node, extAttrs, extElems, weave_nil, textKid_empty] using this

theorem good_elT (name : String) (N : List String) (A : List Attr) (s : String)
    (hname : Harel.Xml.isNCName name = true)
    (hN : (∀ n ∈ N, Harel.Xml.isNCName n = true ∧ n ≠ "xmlns") ∧ N.Nodup)
    (hA : NoNs A) (hS : aNames A <+ N) (hV : ∀ a ∈ A, Txt a.value) (hs : Txt s) :
    Good (el name A (textKid s)) := by
  have := good_nodeN name N A s [] [] 0 hname hN hA hS hV hs (by simp) (extsOk_nil 0)
  simpa [node, extAttrs, extElems, weave_nil] using this

/-! ### Attribute values -/

/-- Attribute values that are XML text. -/
def Vals (A : List Attr) : Prop := ∀ a ∈ A, Txt a.value

theorem vals_append {A B : List Attr} (hA : Vals A) (hB : Vals B) : Vals (A ++ B) := by
  intro a ha; rcases List.mem_append.1 ha with h | h
  · exact hA a h
  · exact hB a h

theorem vals_nil : Vals [] := by simp [Vals]

theorem vals_sAttr {n v : String} (h : Txt v) : Vals [sAttr n v] := by
  intro a ha; simp at ha; subst ha; exact h

theorem vals_optA (n : String) {o : Option String} (h : ∀ s ∈ o, Txt s) : Vals (optA n o) := by
  cases o with
  | none => exact vals_nil
  | some v => exact vals_sAttr (h v rfl)

theorem txt_unwords (ws : List String) (h : ∀ w ∈ ws, isToken w = true) : Txt (unwords ws) := by
  have hw : ∀ w ∈ ws, Txt w := by
    intro w hw
    have := h w hw
    simp only [isToken, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_true] at this
    simp only [Txt, Harel.Xml.isXmlText, List.all_eq_true]
    intro c hc; have := this.2 c hc; simp_all
  induction ws with
  | nil => decide
  | cons w ws ih =>
    cases ws with
    | nil => simpa [unwords] using hw w (by simp)
    | cons w' ws =>
      have h1 := hw w (by simp)
      have h2 := ih (fun v hv => h v (by simp [hv])) (fun v hv => hw v (by simp [hv]))
      simp only [unwords] at h2 ⊢
      simp only [Txt, Harel.Xml.isXmlText, String.toList_append, List.all_append, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨h1, by decide⟩, h2⟩

theorem vals_listA (n : String) {ws : List String} (h : ∀ w ∈ ws, isToken w = true) : Vals (listA n ws) := by
  unfold listA; split
  · exact vals_nil
  · exact vals_sAttr (txt_unwords ws h)

theorem vals_ite (b : Bool) (n v : String) (h : Txt v) : Vals (if b then [sAttr n v] else []) := by
  cases b
  · exact vals_nil
  · exact vals_sAttr h

omit [LawfulDmCodec D] in
theorem vals_litOrExpr (lit expr : String) {o : Option (LitOrExpr D)} (h : LitTxt o) :
    Vals (litOrExpr lit expr o) := by
  rcases o with _ | (s | e)
  · exact vals_nil
  · exact vals_sAttr h
  · exact vals_sAttr h

omit [LawfulDmCodec D] in
theorem vals_idSpecA (lit loc : String) {o : IdSpec D} (h : IdTxt o) : Vals (idSpecA lit loc o) := by
  rcases o with _ | s | l
  · exact vals_nil
  · exact vals_sAttr h
  · exact vals_sAttr h

theorem txt_empty : Txt "" := by decide

theorem opt_txt {α : Type} {f : α → String} {o : Option α} (h : ∀ x ∈ o, Txt (f x)) :
    ∀ s ∈ o.map f, Txt s := by
  cases o with
  | none => intro s hs; cases hs
  | some x => intro s hs; cases hs; exact h x rfl

theorem vals_two {n m v w : String} (h1 : Txt v) (h2 : Txt w) : Vals [sAttr n v, sAttr m w] := by
  intro a ha; simp at ha; rcases ha with rfl | rfl
  · exact h1
  · exact h2

theorem good_of_mem {K : List XmlTree} {P : XmlTree → Prop} : (∀ k ∈ K, P k) → ∀ k ∈ K, P k := id

/-! ### Elements -/

omit [LawfulDmCodec D] in
theorem content_good (c : Content D) (h : ContentOk c) : Good (contentX c) := by
  cases c with
  | expr e =>
    exact good_el "content" ["expr"] _ [] (by decide) (by decide) (noNs_sAttr _ _) (sub_sAttr _ _)
      (vals_sAttr h) (by simp)
  | text s =>
    exact good_elT "content" [] [] s (by decide) (by decide) (by simp [NoNs]) (by simp [aNames]) vals_nil h
  | markup m => exact ⟨⟨_, _, _, _, rfl⟩, h.2⟩

omit [LawfulDmCodec D] in
theorem param_good (q : Param D) (h : ParamOk q) : Good (paramX q) := by
  obtain ⟨name, value, xs⟩ := q
  have hv := h.value
  cases value with
  | inl e =>
    exact good_nodeN "param" ["name", "expr", "location"] _ "" [] xs 0 (by decide) (by decide)
      (by simp [NoNs, sAttr]) (by simp [aNames, sAttr]) (vals_two h.name hv) txt_empty (by simp) h.exts
  | inr l =>
    exact good_nodeN "param" ["name", "expr", "location"] _ "" [] xs 0 (by decide) (by decide)
      (by simp [NoNs, sAttr]) (by simp [aNames, sAttr]) (vals_two h.name hv) txt_empty (by simp) h.exts

omit [LawfulDmCodec D] in
theorem tokens_map {ls : List D.Loc} (h : ∀ l ∈ ls, isToken (pL l) = true) :
    ∀ w ∈ ls.map pL, isToken w = true := by
  intro w hw; obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hw; exact h l hl

omit [LawfulDmCodec D] in
theorem send_good (s : Send D) (h : SendOk s) : Good (sendX s) := by
  have hx : sendX s = node "send" (sendA s) "" (s.params.map paramX ++ s.content.toList.map contentX)
      s.extensions := rfl
  rw [hx]
  refine good_nodeN "send" sendN (sendA s) "" _ s.extensions _ (by decide) (by decide) (noNs_sendA s)
    (sub_sendA s) ?_ txt_empty ?_ h.exts
  · exact vals_append (vals_append (vals_append (vals_append (vals_append
      (vals_litOrExpr _ _ h.event) (vals_litOrExpr _ _ h.target)) (vals_litOrExpr _ _ h.type))
      (vals_idSpecA _ _ h.id)) (vals_litOrExpr _ _ h.delay)) (vals_listA _ (tokens_map h.namelist))
  · intro k hk
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk; exact param_good p (h.params p hp)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk; exact content_good c (h.content c (by simpa using hc))

omit [LawfulDmCodec D] in
theorem sub_foreachA (a : D.Expr) (i : D.Loc) (o : Option String) :
    aNames ([sAttr "array" (pE a), sAttr "item" (pL i)] ++ optA "index" o) <+ ["array", "item", "index"] := by
  rw [aNames_append]
  exact List.Sublist.append (List.Sublist.refl ["array", "item"]) (sub_optA "index" o)

set_option linter.unusedSectionVars false in
mutual
theorem action_good : (a : Action D) → ActionOk a → Good (actionX a)
  | .raise e, h =>
    good_el "raise" ["event"] _ [] (by decide) (by decide) (noNs_sAttr _ _) (sub_sAttr _ _) (vals_sAttr h)
      (by simp)
  | .log l e, h =>
    good_el "log" ["label", "expr"] _ [] (by decide) (by decide) (noNs_append (noNs_optA _ _) (noNs_optA _ _))
      (by rw [aNames_append]; exact (sub_optA _ _).append (sub_optA _ _))
      (vals_append (vals_optA _ h.1) (vals_optA _ (opt_txt h.2))) (by simp)
  | .assign l (.expr e), h =>
    good_el "assign" ["location", "expr"] _ [] (by decide) (by decide) (by simp [NoNs, sAttr])
      (by simp [aNames, sAttr]) (vals_two h.1 h.2) (by simp)
  | .assign l (.text s), h =>
    good_elT "assign" ["location"] _ s (by decide) (by decide) (by simp [NoNs, sAttr])
      (by simp [aNames, sAttr]) (by simp only [sAttr, List.mem_singleton, forall_eq]; exact h.1) h.2.1
  | .assign l (.markup m), h => ⟨⟨_, _, _, _, rfl⟩, h.2.2⟩
  | .script e, h =>
    good_elT "script" [] [] (pE e) (by decide) (by decide) (by simp [NoNs]) (by simp [aNames]) vals_nil h
  | .cond [], h => absurd h id
  | .cond (.mk g b :: cs), h =>
    good_el "if" ["cond"] _ _ (by decide) (by decide) (noNs_optA _ _) (sub_optA _ _) (vals_optA _ (opt_txt h.1))
      (fun k hk => by
        rcases List.mem_append.1 hk with hk | hk
        · exact actions_good b h.2.1 k hk
        · exact clauses_good cs h.2.2 k hk)
  | .foreach a x ix b, h =>
    good_el "foreach" ["array", "item", "index"] _ _ (by decide) (by decide)
      (noNs_append (by simp [NoNs, sAttr]) (noNs_optA _ _))
      (sub_foreachA _ _ _)
      (vals_append (vals_two h.1 h.2.1) (vals_optA _ (opt_txt h.2.2.1))) (actions_good b h.2.2.2)
  | .send s, h => send_good s h
  | .cancel s, h =>
    good_el "cancel" ["sendid", "sendidexpr"] _ [] (by decide) (by decide) (noNs_litOrExpr _ _ _)
      (sub_litOrExpr _ _ _) (vals_litOrExpr _ _ h) (by simp)
  | .foreign x, h => by
    obtain ⟨attrs, kids, hv, -, -, hwf⟩ := h
    simp only [actionX, foreignX, hv]
    exact ⟨⟨_, _, _, _, rfl⟩, hwf⟩
theorem actions_good : (b : List (Action D)) → ActionsOk b → ∀ t ∈ actionsX b, Good t
  | [], _ => by simp [actionsX]
  | a :: b, h => by
    intro t ht
    rw [actionsX_cons] at ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact action_good a h.1
    · exact actions_good b h.2 t ht
theorem clauses_good : (cs : List (Clause D)) → ClausesOk cs → ∀ t ∈ clausesX cs, Good t
  | [], _ => by simp [clausesX]
  | .mk g b :: cs, h => by
    intro t ht
    simp only [clausesX, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | ht | ht
    · cases g with
      | none =>
        show Good (el "else" [] [])
        exact good_el "else" [] [] [] (by decide) (by decide) (by simp [NoNs]) (by simp [aNames]) vals_nil
          (by simp)
      | some e =>
        show Good (el "elseif" [sAttr "cond" (pE e)] [])
        exact good_el "elseif" ["cond"] _ [] (by decide) (by decide) (noNs_sAttr _ _) (sub_sAttr _ _)
          (vals_sAttr (h.1 e rfl)) (by simp)
    · exact actions_good b h.2.1 t ht
    · exact clauses_good cs h.2.2 t ht
end

theorem txt_lit {s : String} (h : Harel.Xml.isXmlText s = true) : Txt s := h

theorem transition_good (t : Transition D) (h : TransitionOk t) : Good (transitionX t) := by
  have hx : transitionX t = node "transition" (transA t) "" (actionsX t.body) t.extensions := rfl
  rw [hx]
  refine good_nodeN "transition" ["event", "cond", "target", "type"] (transA t) "" _ t.extensions 0
    (by decide) (by decide) (noNs_transA t) (sub_transA t) ?_ txt_empty (actions_good t.body h.body)
    ⟨t.extensions, [], by simp, h.exts, by simp, by simp, h.keys⟩
  exact vals_append (vals_append (vals_append (vals_listA _ h.events) (vals_optA _ (opt_txt h.cond)))
    (vals_listA _ h.targets)) (vals_ite _ _ _ (by decide))

theorem block_good (name : String) (hn : Harel.Xml.isNCName name = true) (b : List (Action D))
    (h : ActionsOk b) : Good (el name [] (actionsX b)) :=
  good_el name [] [] _ hn (by decide) (by simp [NoNs]) (by simp [aNames]) vals_nil (actions_good b h)

omit [LawfulDmCodec D] in
theorem data_good (d : DataDecl D) (h : DataOk d) : Good (dataX d) := by
  obtain ⟨id, expr, src, content, xs⟩ := d
  have hA : NoNs (sAttr "id" id :: optA "expr" (expr.map pE) ++ optA "src" src) :=
    noNs_append (noNs_append (noNs_sAttr _ _) (noNs_optA _ _)) (noNs_optA _ _)
  have hS : aNames (sAttr "id" id :: optA "expr" (expr.map pE) ++ optA "src" src) <+ ["id", "expr", "src"] := by
    rw [aNames_append, show sAttr "id" id :: optA "expr" (expr.map pE) =
      [sAttr "id" id] ++ optA "expr" (expr.map pE) from rfl, aNames_append]
    exact ((sub_sAttr _ _).append (sub_optA _ _)).append (sub_optA _ _)
  have hV : Vals (sAttr "id" id :: optA "expr" (expr.map pE) ++ optA "src" src) := by
    rw [show sAttr "id" id :: optA "expr" (expr.map pE) = [sAttr "id" id] ++ optA "expr" (expr.map pE) from rfl]
    exact vals_append (vals_append (vals_sAttr h.id) (vals_optA _ (opt_txt h.expr))) (vals_optA _ h.src)
  have hc := h.content
  have hx := h.exts
  rcases content with _ | (e | t | m)
  · exact good_nodeN "data" ["id", "expr", "src"] _ "" [] xs 0 (by decide) (by decide) hA hS hV txt_empty
      (by simp) hx
  · exact good_nodeN "data" ["id", "expr", "src"] _ "" [contentX (.expr e)] xs 1 (by decide) (by decide) hA hS
      hV txt_empty (by intro k hk; simp at hk; subst hk; exact content_good _ hc) hx
  · exact good_nodeN "data" ["id", "expr", "src"] _ t [] xs 0 (by decide) (by decide) hA hS hV hc.2
      (by simp) hx
  · exact good_nodeN "data" ["id", "expr", "src"] _ "" [contentX (.markup m)] xs 1 (by decide) (by decide) hA hS
      hV txt_empty (by intro k hk; simp at hk; subst hk; exact content_good _ hc) hx

omit [LawfulDmCodec D] in
theorem datamodel_good (ds : List (DataDecl D)) (h : ∀ d ∈ ds, DataOk d) : ∀ t ∈ datamodelX ds, Good t := by
  intro t ht
  unfold datamodelX at ht; split at ht
  · simp at ht
  · simp at ht; subst ht
    exact good_el "datamodel" [] [] _ (by decide) (by decide) (by simp [NoNs]) (by simp [aNames]) vals_nil
      (fun k hk => by obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hk; exact data_good d (h d hd))

omit [LawfulDmCodec D] in
theorem donedata_good (d : DoneData D) (h : DoneDataOk d) : Good (donedataX d) :=
  good_el "donedata" [] [] _ (by decide) (by decide) (by simp [NoNs]) (by simp [aNames]) vals_nil (by
    intro k hk
    rcases List.mem_append.1 hk with hk | hk
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk; exact content_good c (h.content c (by simpa using hc))
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk; exact param_good p (h.params p hp))

theorem invoke_good (v : Invoke D) (h : InvokeOk v) : Good (invokeX v) := by
  have hx : invokeX v = node "invoke" (invokeA v) "" (invokeK v) v.extensions := rfl
  rw [hx]
  refine good_nodeN "invoke" ["type", "typeexpr", "src", "srcexpr", "id", "idlocation", "namelist", "autoforward"]
    (invokeA v) "" _ v.extensions _ (by decide) (by decide) (noNs_invokeA v) (sub_invokeA v) ?_ txt_empty ?_
    h.exts
  · exact vals_append (vals_append (vals_append (vals_append (vals_litOrExpr _ _ h.type)
      (vals_litOrExpr _ _ h.src)) (vals_idSpecA _ _ h.id)) (vals_listA _ (tokens_map h.namelist)))
      (vals_ite _ _ _ (by decide))
  · intro k hk
    simp only [invokeK, List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk; exact param_good p (h.params p hp)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk; exact content_good c (h.content c (by simpa using hc))
    · split at hk
      · simp at hk
      · simp at hk; subst hk; exact block_good "finalize" (by decide) _ h.finalize

theorem initial_good (k : Kind) (ini : Option (Initial D)) (h : InitialOk k ini) : ∀ t ∈ initialX ini, Good t := by
  intro t ht
  rcases ini with _ | (a | ⟨ts, b, xs⟩)
  · simp [initialX] at ht
  · simp [initialX] at ht
  · simp only [initialX, List.mem_singleton] at ht; subst ht
    exact good_nodeN "initial" [] [] "" _ xs 1 (by decide) (by decide) (by simp [NoNs]) (by simp [aNames])
      vals_nil txt_empty (fun t ht => by
        simp at ht; subst ht
        exact good_el "transition" ["target"] _ _ (by decide) (by decide) (noNs_listA _ _) (sub_listA _ _)
          (vals_listA _ h.1) (actions_good b h.2.1)) h.2.2

omit [LawfulDmCodec D] in
theorem stateAttrs_ok (sid : String) (k : Kind) (ini : Option (Initial D)) (hid : Txt sid)
    (h : InitialOk k ini) :
    NoNs (sAttr "id" sid :: stateAttrs k ini) ∧ aNames (sAttr "id" sid :: stateAttrs k ini) <+ ["id", "initial", "type"] ∧
      Vals (sAttr "id" sid :: stateAttrs k ini) := by
  refine ⟨by rcases k with _ | _ | _ | deep <;> rcases ini with _ | (a | ⟨_, _, _⟩) <;>
      simp [NoNs, stateAttrs, sAttr],
    by rcases k with _ | _ | _ | deep <;> rcases ini with _ | (a | ⟨_, _, _⟩) <;>
      simp [aNames, stateAttrs, sAttr], ?_⟩
  show Vals ([sAttr "id" sid] ++ stateAttrs k ini)
  refine vals_append (vals_sAttr hid) ?_
  rcases k with _ | _ | _ | deep <;> rcases ini with _ | (a | ⟨_, _, _⟩) <;>
    simp only [stateAttrs, List.nil_append, List.append_nil]
  all_goals first
    | exact vals_nil
    | exact vals_sAttr (txt_unwords _ h.1)
    | exact absurd rfl (h.2 deep)
    | (cases deep <;> exact vals_sAttr (by decide))

set_option linter.unusedSectionVars false in
mutual
theorem state_good : (s : State D) → StateOk s → Good (stateX s)
  | .mk sid k ini ts en ex cs ds is dd xs, h => by
    simp only [StateOk] at h
    obtain ⟨hh, hcs⟩ := h
    rw [stateX_eq]
    simp only [State.kind, State.id, State.initial, State.extensions]
    have hini := hh.initial
    simp only [State.kind, State.initial] at hini
    obtain ⟨hA, hS, hV⟩ := stateAttrs_ok sid k ini hh.id hini
    refine good_nodeN (kindName k) ["id", "initial", "type"] _ "" _ xs _ (by cases k <;> simp only [kindName] <;> decide) (by decide)
      hA hS hV txt_empty ?_ hh.exts
    intro t ht
    simp only [stateK, List.mem_append] at ht
    rcases ht with ((((((ht | ht) | ht) | ht) | ht) | ht) | ht) | ht
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht; exact block_good "onentry" (by decide) b (hh.onentry b hb)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht; exact block_good "onexit" (by decide) b (hh.onexit b hb)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact transition_good u (hh.transitions u hu)
    · exact initial_good k ini hini t ht
    · exact states_good cs hcs t ht
    · exact datamodel_good ds hh.data t ht
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht; exact invoke_good v (hh.invokes v hv)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht; exact donedata_good d (hh.donedata d (by simpa [State.donedata] using hd))
theorem states_good : (cs : List (State D)) → StatesOk cs → ∀ t ∈ statesX cs, Good t
  | [], _ => by simp [statesX]
  | c :: cs, h => by
    intro t ht
    simp only [statesX, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact state_good c h.1
    · exact states_good cs h.2 t ht
end

theorem exportChart_good (c : Chart D) (h : Exportable c) : Good (exportChart c) := by
  rw [exportChart_eq]
  have hV : Vals (chartA c) := vals_append (vals_append (vals_append (vals_sAttr (by decide))
    (vals_optA _ h.name)) (vals_listA _ h.initial)) (vals_two h.dmName (by cases c.binding <;> decide))
  obtain ⟨h1, h2⟩ := attrs_good (chartA c) ["version", "name", "initial", "datamodel", "binding"]
    (noNs_chartA c) (sub_chartA c) (by decide) hV
  refine good_node "scxml" _ "" _ c.extensions _ (by decide) ?_ ?_ txt_empty ?_ h.exts
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact h1 a ha
    · simp at ha; subst ha
      refine ⟨?_, Or.inr rfl⟩
      unfold variantName; split <;> decide
  · simp only [Harel.Xml.attrKeys, List.map_append] at h2 ⊢
    rw [List.nodup_append]
    refine ⟨h2, by simp, ?_⟩
    intro k1 hk1 k2 hk2 he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hk1
    simp at hk2; subst hk2
    simp only [Prod.mk.injEq] at he
    have := noNs_chartA c a ha
    rw [he.1] at this; exact absurd this (by decide)
  · intro t ht
    simp only [chartK, List.mem_append] at ht
    rcases ht with (ht | ht) | ht
    · exact datamodel_good c.data h.data t ht
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ht
      exact good_elT "script" [] [] _ (by decide) (by decide) (by simp [NoNs]) (by simp [aNames]) vals_nil
        (h.script e (by simpa using he))
    · exact states_good c.states h.states t ht

/-- The tree a chart is exported as is well-formed XML. -/
-- @tg: implements:: [[openspec:scxml-format#SCXML Round Trip]]
-- @tg: implements:: [[openspec:scxml-format#SCXML Export]]
theorem print_wfXml (c : Chart D) (h : Exportable c) : Harel.Xml.WFXml (exportChart c) := by
  obtain ⟨⟨ns, name, attrs, kids, he⟩, hwf⟩ := exportChart_good c h
  rw [he] at hwf ⊢
  exact hwf

/-- Parsing the SCXML text a chart is printed as returns the chart. -/
-- @tg: implements:: [[openspec:scxml-format#SCXML Round Trip]]
theorem parse_print (c : Chart D) (h : Exportable c) : parse (D := D) (print c) = .ok c := by
  simp only [parse, print, Harel.Xml.parse_print _ (print_wfXml c h), elab_print c h]

end Harel.Scxml
