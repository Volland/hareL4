import Harel.Xml.Print
import Harel.Xml.Parse

/-!
# Round trip

`parse` produces well-formed trees (`parse_wf`), and parsing the normal-form print of a
well-formed tree gives the tree back (`parse_print`). The proof follows the printer: lexical
lemmas for names and escapes, the attribute loop, namespace resolution of a printed start tag,
and then elements and content together by induction on the parser's fuel.
-/

namespace Harel.Xml

/-! ## Characters -/

section Chars
variable {c : Char}

theorem nsc_not_ws (h : isNameStartChar c = true) : isWs c = false := by
  cases hw : isWs c
  · rfl
  · simp only [isWs, Bool.or_eq_true, beq_iff_eq] at hw
    rcases hw with ((rfl | rfl) | rfl) | rfl <;> revert h <;> decide

theorem nsc_ne {d : Char} (h : isNameStartChar c = true) (hd : isNameStartChar d = false) :
    c ≠ d := by
  rintro rfl; rw [h] at hd; cases hd

end Chars

/-! ## Names -/

theorem takeName_app (l r : List Char) (hl : l.all isNameChar = true)
    (hr : ∀ c ∈ r.head?, isNameChar c = false) : takeName (l ++ r) = (l, r) := by
  induction l with
  | nil =>
    cases r with
    | nil => rfl
    | cons c r => simp [takeName, hr c rfl]
  | cons c l ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp [takeName, hl.1, ih hl.2]

/-- The names of a qualified name are `NCName`s. -/
def qnOk (qn : QName) : Prop := isNCNameList qn.2 = true ∧ ∀ p ∈ qn.1, isNCNameList p = true

theorem ncname_app (l r : List Char) (hl : isNCNameList l = true)
    (hr : ∀ c ∈ r.head?, isNameChar c = false) : ncname (l ++ r) = some (l, r) := by
  cases l with
  | nil => cases hl
  | cons c l =>
    simp only [isNCNameList, Bool.and_eq_true] at hl
    have : (c :: l).all isNameChar = true := by
      simp [List.all_cons, isNameChar_of_start hl.1, hl.2]
    simp only [List.cons_append, ncname, hl.1, ite_true]
    rw [← List.cons_append, takeName_app _ _ this hr]

theorem qname_qtext (qn : QName) (r : List Char) (hq : qnOk qn)
    (hr : ∀ c ∈ r.head?, isNameChar c = false ∧ c ≠ ':') : qname (qtext qn ++ r) = some (qn, r) := by
  obtain ⟨p?, l⟩ := qn
  obtain ⟨hl, hp⟩ := hq
  have hr' : ∀ c ∈ r.head?, isNameChar c = false := fun c h => (hr c h).1
  cases p? with
  | none =>
    simp only [qtext, qname, ncname_app _ _ hl hr']
    cases r with
    | nil => rfl
    | cons c r =>
      have := hr c rfl
      simp [this.2]
  | some p =>
    simp only [qtext, qname, List.append_assoc, List.cons_append]
    rw [ncname_app _ _ (hp p rfl) (by intro c h; cases h; decide)]
    simp [ncname_app _ _ hl hr']

theorem qtext_head (qn : QName) (hq : qnOk qn) :
    ∃ c q, qtext qn = c :: q ∧ isNameStartChar c = true := by
  obtain ⟨p?, l⟩ := qn
  obtain ⟨hl, hp⟩ := hq
  cases p? with
  | none =>
    cases l with
    | nil => cases hl
    | cons c l => exact ⟨c, l, rfl, by simp only [isNCNameList, Bool.and_eq_true] at hl; exact hl.1⟩
  | some p =>
    have := hp p rfl
    cases p with
    | nil => cases this
    | cons c p =>
      exact ⟨c, _, rfl, by simp only [isNCNameList, Bool.and_eq_true] at this; exact this.1⟩

theorem skipWs_cons {c : Char} (r : List Char) (h : isWs c = false) : skipWs (c :: r) = c :: r := by
  simp [skipWs, h]

theorem skipWs_space (r : List Char) : skipWs (' ' :: r) = skipWs r := rfl

/-! ## Escapes -/

theorem decode13 (r : List Char) : decodeRef ('#' :: '1' :: '3' :: ';' :: r) = .ok ('\r', r) := by
  rfl
theorem decode9 (r : List Char) : decodeRef ('#' :: '9' :: ';' :: r) = .ok ('\t', r) := by
  rfl
theorem decode10 (r : List Char) : decodeRef ('#' :: '1' :: '0' :: ';' :: r) = .ok ('\n', r) := by
  rfl

theorem escChar_ne_nil (a : Bool) (c : Char) : escChar a c ≠ [] := by
  unfold escChar; repeat' split
  all_goals simp

theorem length_esc (a : Bool) (s : List Char) : s.length ≤ (esc a s).length := by
  induction s with
  | nil => simp [esc]
  | cons c s ih =>
    have := escChar_ne_nil a c
    have : 1 ≤ (escChar a c).length := by cases h : escChar a c <;> simp_all
    simp only [esc, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

theorem gt_not_mem_escChar (c : Char) : '>' ∉ escChar false c := by
  unfold escChar; repeat' split
  all_goals (simp only [List.mem_cons, List.not_mem_nil, or_false]; intro h; first | (revert h; decide) | (subst h; simp_all))

theorem gt_not_mem_esc (s : List Char) : '>' ∉ esc false s := by
  simp only [esc, List.mem_flatMap, not_exists, not_and]
  exact fun c _ => gt_not_mem_escChar c

theorem take2_ne (L r : List Char) (h : '>' ∉ L) : (L ++ '<' :: r).take 2 ≠ [']', '>'] := by
  match L, h with
  | [], _ => simp
  | [x], _ => simp
  | x :: y :: L, h =>
    simp only [List.mem_cons, not_or] at h
    simp only [List.cons_append, List.take_succ_cons, List.take_zero, ne_eq, List.cons.injEq,
      and_true, not_and]
    exact fun _ hy => h.2.1 hy.symm

theorem textRun_escChar (n : Nat) (c : Char) (t : List Char) (hc : isXmlChar c = true)
    (ht : t.take 2 ≠ [']', '>']) : textRun (n + 1) (escChar false c ++ t) = consOk c (textRun n t) := by
  by_cases h1 : c = '&'
  · subst h1; rfl
  by_cases h2 : c = '<'
  · subst h2; rfl
  by_cases h3 : c = '>'
  · subst h3; rfl
  by_cases h4 : c = '\r'
  · subst h4; simp only [escChar]; simp [textRun, decode13]
  have : escChar false c = [c] := by simp [escChar, h1, h2, h3, h4]
  rw [this]
  simp [textRun, h1, h2, h4, hc, ht]

theorem textRun_esc (s r : List Char) (n : Nat) (hs : ∀ c ∈ s, isXmlChar c = true)
    (hn : s.length < n) : textRun n (esc false s ++ '<' :: r) = .ok (s, '<' :: r) := by
  induction s generalizing n with
  | nil =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp [esc, textRun]
  | cons c s ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [show esc false (c :: s) = escChar false c ++ esc false s by simp [esc], List.append_assoc]
    rw [textRun_escChar _ _ _ (hs c (by simp)) (take2_ne _ _ (gt_not_mem_esc s))]
    rw [ih m (fun c h => hs c (by simp [h])) (by simp at hn; omega)]
    rfl

theorem attrVal_escChar (n : Nat) (c : Char) (t : List Char) (hc : isXmlChar c = true) :
    attrVal (n + 1) '"' (escChar true c ++ t) = consOk c (attrVal n '"' t) := by
  by_cases h1 : c = '&'
  · subst h1; rfl
  by_cases h2 : c = '<'
  · subst h2; rfl
  by_cases h3 : c = '>'
  · subst h3; rfl
  by_cases h4 : c = '\r'
  · subst h4; simp only [escChar]; simp [attrVal, decode13]
  by_cases h5 : c = '"'
  · subst h5; rfl
  by_cases h6 : c = '\t'
  · subst h6; simp only [escChar]; simp [attrVal, decode9]
  by_cases h7 : c = '\n'
  · subst h7; simp only [escChar]; simp [attrVal, decode10]
  have : escChar true c = [c] := by simp [escChar, h1, h2, h3, h4, h5, h6, h7]
  rw [this]
  simp [attrVal, h1, h2, h4, h5, h6, h7, hc]

theorem attrVal_esc (v r : List Char) (n : Nat) (hv : ∀ c ∈ v, isXmlChar c = true)
    (hn : v.length < n) : attrVal n '"' (esc true v ++ '"' :: r) = .ok (v, r) := by
  induction v generalizing n with
  | nil =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp [esc, attrVal]
  | cons c v ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [show esc true (c :: v) = escChar true c ++ esc true v by simp [esc], List.append_assoc]
    rw [attrVal_escChar _ _ _ (hv c (by simp))]
    rw [ih m (fun c h => hv c (by simp [h])) (by simp at hn; omega)]
    rfl

/-! ## Attributes -/

/-- A raw attribute the printer can write: `NCName`s and XML characters. -/
def rawOk (a : RawAttr) : Prop := qnOk a.1 ∧ ∀ c ∈ a.2, isXmlChar c = true

theorem attrs_print (R : List RawAttr) (E : List Char) (n : Nat) (hR : ∀ a ∈ R, rawOk a)
    (hE : E.head? = some '/' ∨ E.head? = some '>') (hn : R.length < n) :
    attrs n (R.flatMap printRaw ++ E) = .ok (R, E) := by
  induction R generalizing n with
  | nil =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    obtain ⟨e, E, rfl⟩ : ∃ e E', E = e :: E' := by cases E <;> simp_all
    have he : e = '/' ∨ e = '>' := by simpa using hE
    rcases he with rfl | rfl <;> rfl
  | cons a R ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    obtain ⟨ha, hv⟩ := hR a (by simp)
    obtain ⟨c, q, hq, hc⟩ := qtext_head a.1 ha
    have hrest := ih m (fun b hb => hR b (by simp [hb])) (by simp at hn; omega)
    have hq' := qname_qtext a.1 ('=' :: '"' :: (esc true a.2 ++ '"' :: (R.flatMap printRaw ++ E)))
      ha (by intro d hd; cases hd; decide)
    rw [hq] at hq'
    have h1 : (c == '/') = false := beq_false_of_ne (nsc_ne hc (by decide))
    have h2 : (c == '>') = false := beq_false_of_ne (nsc_ne hc (by decide))
    have hlen := length_esc true a.2
    simp only [List.flatMap_cons, printRaw, hq, List.cons_append, List.append_assoc] at hq' ⊢
    simp only [attrs, skipWs_space, skipWs_cons _ (nsc_not_ws hc), h1, h2]
    have hsp : isWs ' ' = true := by decide
    simp only [List.nil_append, Bool.false_or, Bool.false_eq_true, ite_false, List.head?_cons,
      Option.map_some, hsp, bne_self_eq_false, hq', skipWs_cons _ (show isWs '=' = false by decide),
      skipWs_cons _ (show isWs '"' = false by decide)]
    rw [attrVal_esc _ _ _ hv (by simp; omega)]
    simp [hrest]

/-! ## Namespaces -/

theorem pfx_ne_nil (k : Nat) : pfx k ≠ [] := by simp [pfx]

theorem pfx_inj {i j : Nat} (h : pfx i = pfx j) : i = j := by
  have := congrArg List.length h; simp [pfx] at this; omega

theorem pfx_head (k : Nat) : (pfx k).head? = some 'n' := by simp [pfx, List.replicate_succ]

theorem pfx_ne_xmlnsL (k : Nat) : (pfx k == xmlnsL) = false := by
  apply beq_false_of_ne; intro h; have := congrArg List.head? h; rw [pfx_head] at this
  simp [xmlnsL] at this

theorem pfx_ne_xmlL (k : Nat) : (pfx k == xmlL) = false := by
  apply beq_false_of_ne; intro h; have := congrArg List.head? h; rw [pfx_head] at this
  simp [xmlL] at this

theorem pfx_ncname (k : Nat) : isNCNameList (pfx k) = true := by
  simp only [pfx, List.replicate_succ, isNCNameList, Bool.and_eq_true, List.all_eq_true,
    List.mem_replicate]
  exact ⟨by decide, fun c h => h.2 ▸ by decide⟩

/-- The bindings of the generated prefixes, from the `k`-th. -/
def bindsFrom : Nat → List String → Scope
  | _, [] => []
  | k, u :: us => (pfx k, u) :: bindsFrom (k + 1) us

theorem bindsFrom_fst (k : Nat) (us : List String) :
    ∀ x ∈ bindsFrom k us, ∃ j, k ≤ j ∧ x.1 = pfx j := by
  induction us generalizing k with
  | nil => simp [bindsFrom]
  | cons u us ih =>
    intro x hx
    simp only [bindsFrom, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨k, Nat.le_refl _, rfl⟩
    · obtain ⟨j, hj, h⟩ := ih (k + 1) x hx; exact ⟨j, by omega, h⟩

theorem nodup_binds (k : Nat) (us : List String) : ((bindsFrom k us).map (·.1)).Nodup := by
  induction us generalizing k with
  | nil => simp [bindsFrom]
  | cons u us ih =>
    simp only [bindsFrom, List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih (k + 1)⟩
    rintro ⟨x, hx, he⟩
    obtain ⟨j, hj, h⟩ := bindsFrom_fst (k + 1) us x hx
    have := pfx_inj (h.symm.trans he); omega

theorem find_binds (k : Nat) (us : List String) (u : String) (hu : u ∈ us) :
    (bindsFrom k us).find? (fun b => b.1 == pfx (k + indexIn u us)) =
      some (pfx (k + indexIn u us), u) := by
  induction us generalizing k with
  | nil => cases hu
  | cons v vs ih =>
    by_cases hv : v = u
    · subst hv; simp [bindsFrom, indexIn]
    · have hu' : u ∈ vs := (List.mem_cons.1 hu).resolve_left (fun h => hv h.symm)
      have hne : (pfx k == pfx (k + (indexIn u vs + 1))) = false :=
        beq_false_of_ne fun h => by have := pfx_inj h; omega
      simp only [bindsFrom, indexIn, beq_iff_eq, hv, ite_false, List.find?_cons, hne]
      rw [show k + (indexIn u vs + 1) = k + 1 + indexIn u vs by omega]
      exact ih (k + 1) hu'

theorem mem_foldl_addUniq (l acc : List String) (u : String) :
    u ∈ l.foldl addUniq acc ↔ u ∈ acc ∨ u ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons v l ih =>
    simp only [List.foldl_cons, ih, addUniq, List.mem_cons]
    by_cases hv : v ∈ acc
    · simp only [hv, ite_true]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hv
        · exact Or.inr h
    · simp only [hv, ite_false, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h

theorem mem_attrNss (as : List Attr) (u : String) :
    u ∈ attrNss as ↔ u ≠ "" ∧ u ≠ xmlNs ∧ ∃ a ∈ as, a.ns = u := by
  simp only [attrNss, mem_foldl_addUniq, List.not_mem_nil, false_or, List.mem_filter,
    List.mem_map, Bool.and_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h1, h2⟩; exact ⟨h1, h2, a, ha, rfl⟩
  · rintro ⟨h1, h2, a, ha, rfl⟩; exact ⟨⟨a, ha, rfl⟩, h1, h2⟩

theorem xmlnsL_eq : xmlnsL = "xmlns".toList := by decide

theorem declsOf_declRaws (k : Nat) (us : List String) (X : List RawAttr) (ds : Scope)
    (hus : ∀ u ∈ us, u ≠ "" ∧ u ≠ xmlNs ∧ u ≠ xmlnsNs) (hX : declsOf X = .ok ds) :
    declsOf (declRaws k us ++ X) = .ok (bindsFrom k us ++ ds) := by
  induction us generalizing k with
  | nil => simpa [declRaws, bindsFrom] using hX
  | cons u us ih =>
    obtain ⟨h1, h2, h3⟩ := hus u (by simp)
    have := ih (k + 1) (fun v hv => hus v (by simp [hv]))
    have he : u.toList.isEmpty = false := by
      simp [String.toList_eq_nil_iff, h1]
    simp [declRaws, declsOf, he, pfx_ne_xmlnsL, pfx_ne_xmlL, String.ofList_toList, h2, h3, this,
      bindsFrom]

theorem attrOk_xmlns {a : Attr} (h : attrOk a = true) (hn : a.ns = "") :
    (a.name.toList == xmlnsL) = false := by
  apply beq_false_of_ne; intro he
  rw [xmlnsL_eq, String.toList_inj] at he
  simp [attrOk, hn, he] at h

theorem declsOf_attrRaws (us : List String) (as : List Attr) (h : ∀ a ∈ as, attrOk a = true) :
    declsOf (as.map (attrRaw us)) = .ok [] := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ih := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, attrRaw, attrQ]
    by_cases h1 : a.ns = ""
    · simp [h1, declsOf, attrOk_xmlns (h a (by simp)) h1, ih]
    · by_cases h2 : a.ns = xmlNs
      · have : xmlNs ≠ "" := h2 ▸ h1
        simp [h2, this, declsOf, ih, show (xmlL == xmlnsL) = false by decide]
      · simp [h1, h2, declsOf, ih, pfx_ne_xmlnsL]

theorem resolveAttrs_declRaws (sc : Scope) (k : Nat) (us : List String) (X : List RawAttr) :
    resolveAttrs sc (declRaws k us ++ X) = resolveAttrs sc X := by
  induction us generalizing k with
  | nil => rfl
  | cons u us ih => simp [declRaws, resolveAttrs, ih]

theorem resolveAttrs_attrRaws (sc : Scope) (us : List String) (as : List Attr)
    (h : ∀ a ∈ as, attrOk a = true)
    (hl : ∀ a ∈ as, a.ns ≠ "" → a.ns ≠ xmlNs → lookupNs sc (pfx (indexIn a.ns us)) = some a.ns) :
    resolveAttrs sc (as.map (attrRaw us)) = .ok as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ih := ih (fun b hb => h b (by simp [hb])) (fun b hb => hl b (by simp [hb]))
    obtain ⟨ns, name, value⟩ := a
    simp only [List.map_cons, attrRaw, attrQ]
    by_cases h1 : ns = ""
    · subst h1
      have hx := ne_of_beq_false (attrOk_xmlns (h ⟨"", name, value⟩ (by simp)) rfl)
      simp [resolveAttrs, hx, ih, String.ofList_toList]
    · by_cases h2 : ns = xmlNs
      · subst h2
        simp [h1, resolveAttrs, ih, show (xmlL == xmlnsL) = false by decide, lookupNs,
          String.ofList_toList]
      · have := hl ⟨ns, name, value⟩ (by simp) h1 h2
        simp_all [resolveAttrs, pfx_ne_xmlnsL, String.ofList_toList]

theorem resolveStart_print (scope : Scope) (ns name : String) (as : List Attr)
    (h : ∀ a ∈ as, attrOk a = true) :
    ∃ scope', resolveStart scope (none, name.toList) (startRaws ns as) =
      .ok (scope', ns, name, as) := by
  have hus : ∀ u ∈ attrNss as, u ≠ "" ∧ u ≠ xmlNs ∧ u ≠ xmlnsNs := by
    intro u hu
    obtain ⟨h1, h2, a, ha, rfl⟩ := (mem_attrNss as u).1 hu
    refine ⟨h1, h2, ?_⟩
    have := h a ha
    simp only [attrOk, Bool.and_eq_true, bne_iff_ne] at this
    exact this.1.2
  have hd : declsOf (startRaws ns as) = .ok (([], ns) :: bindsFrom 0 (attrNss as)) := by
    simp [startRaws, declsOf, xmlnsL,
      declsOf_declRaws 0 _ _ _ hus (declsOf_attrRaws _ as h), String.ofList_toList]
  have hnd : ((([], ns) :: bindsFrom 0 (attrNss as)).map (·.1)).Nodup := by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    refine ⟨fun x hx he => ?_, nodup_binds 0 _⟩
    obtain ⟨j, -, hj⟩ := bindsFrom_fst 0 _ x hx
    exact pfx_ne_nil j (hj ▸ he)
  refine ⟨([], ns) :: (bindsFrom 0 (attrNss as) ++ scope), ?_⟩
  have hl : ∀ a ∈ as, a.ns ≠ "" → a.ns ≠ xmlNs →
      lookupNs (([], ns) :: (bindsFrom 0 (attrNss as) ++ scope)) (pfx (indexIn a.ns (attrNss as))) =
        some a.ns := by
    intro a ha h1 h2
    have hm : a.ns ∈ attrNss as := (mem_attrNss as a.ns).2 ⟨h1, h2, a, ha, rfl⟩
    have := find_binds 0 _ _ hm
    simp only [Nat.zero_add] at this
    have hne : (([] : List Char) == pfx (indexIn a.ns (attrNss as))) = false :=
      beq_false_of_ne (fun h => pfx_ne_nil _ h.symm)
    simp [lookupNs, pfx_ne_xmlL, List.find?_append, this, hne]
  simp only [resolveStart, hd, hnd, ite_true, elemNs, List.cons_append,
    List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some]
  simp only [startRaws, resolveAttrs, xmlnsL, resolveAttrs_declRaws, beq_self_eq_true, ite_true]
  rw [resolveAttrs_attrRaws _ _ as h hl]
  simp [String.ofList_toList]

/-! ## Elements and content -/

mutual
/-- The fuel `element` needs for a node. -/
def size : XmlTree → Nat
  | .elem _ _ _ cs => sizeList cs + 1
  | .text _ => 0
/-- The fuel `content` needs for a list of children. -/
def sizeList : List XmlTree → Nat
  | [] => 1
  | t :: ts => size t + sizeList ts
end

theorem sizeList_pos (cs : List XmlTree) : 1 ≤ sizeList cs := by
  induction cs with
  | nil => simp [sizeList]
  | cons t ts ih => simp only [sizeList]; omega

/-- The children read so far do not end with a text node. -/
def LastNotText (acc : List XmlTree) : Prop := ∀ s, acc.getLast? ≠ some (.text s)

theorem lastNotText_elem (acc : List XmlTree) (ns name as cs) :
    LastNotText (acc ++ [.elem ns name as cs]) := by
  intro s h; simp at h

theorem pushText_nil (acc : List XmlTree) : pushText acc [] = acc := by simp [pushText]

theorem pushText_last (acc : List XmlTree) (t : List Char) (ha : LastNotText acc) (ht : t ≠ []) :
    pushText acc t = acc ++ [.text (String.ofList t)] := by
  unfold pushText
  have : t.isEmpty = false := by cases t <;> simp_all
  simp only [this, Bool.false_eq_true, ite_false]
  split
  · next s h => exact absurd h (ha s)
  · rfl

theorem textRun_lt (n : Nat) (r : List Char) : textRun (n + 1) ('<' :: r) = .ok ([], '<' :: r) := rfl

theorem ncname_cons {l : List Char} (h : isNCNameList l = true) :
    ∃ c q, l = c :: q ∧ isNameStartChar c = true := by
  cases l with
  | nil => cases h
  | cons c q => exact ⟨c, q, rfl, by simp only [isNCNameList, Bool.and_eq_true] at h; exact h.1⟩

theorem mem_declRaws (k : Nat) (us : List String) :
    ∀ x ∈ declRaws k us, ∃ j u, u ∈ us ∧ x = ((some xmlnsL, pfx j), u.toList) := by
  induction us generalizing k with
  | nil => simp [declRaws]
  | cons u us ih =>
    intro x hx
    simp only [declRaws, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨k, u, by simp, rfl⟩
    · obtain ⟨j, v, hv, rfl⟩ := ih (k + 1) x hx; exact ⟨j, v, by simp [hv], rfl⟩

theorem xmlText_chars {s : String} (h : isXmlText s = true) : ∀ c ∈ s.toList, isXmlChar c = true :=
  List.all_eq_true.1 h

theorem startRaws_ok (ns : String) (as : List Attr) (hns : isXmlText ns = true)
    (h : ∀ a ∈ as, attrOk a = true) : ∀ x ∈ startRaws ns as, rawOk x := by
  have hx : isNCNameList xmlnsL = true := by decide
  intro x hx'
  simp only [startRaws, List.mem_cons, List.mem_append, List.mem_map] at hx'
  rcases hx' with rfl | hd | ⟨a, ha, rfl⟩
  · exact ⟨⟨hx, by simp⟩, xmlText_chars hns⟩
  · obtain ⟨j, u, hu, rfl⟩ := mem_declRaws 0 _ x hd
    obtain ⟨-, -, a, ha, rfl⟩ := (mem_attrNss as u).1 hu
    have := h a ha
    simp only [attrOk, Bool.and_eq_true] at this
    exact ⟨⟨pfx_ncname j, by simp [hx]⟩, xmlText_chars this.1.1.2⟩
  · have := h a ha
    simp only [attrOk, Bool.and_eq_true] at this
    have hn : isNCNameList a.name.toList = true := this.1.1.1.1
    refine ⟨?_, xmlText_chars this.1.1.1.2⟩
    simp only [attrRaw, attrQ]
    split
    · exact ⟨hn, by simp⟩
    · split
      · exact ⟨hn, by simp only [Option.mem_def, Option.some.injEq]; rintro _ rfl; decide⟩
      · exact ⟨hn, by simp only [Option.mem_def, Option.some.injEq]; rintro _ rfl; exact pfx_ncname _⟩

theorem length_printRaws (R : List RawAttr) : R.length ≤ (R.flatMap printRaw).length := by
  induction R with
  | nil => simp
  | cons a R ih => simp only [List.flatMap_cons, List.length_append, printRaw, List.length_cons,
      List.length_cons]; omega

theorem printNode_elem (ns name : String) (as : List Attr) (cs : List XmlTree) (X : List Char) :
    printNode (.elem ns name as cs) ++ X = '<' :: name.toList ++ ((startRaws ns as).flatMap printRaw ++
      (match cs with
       | [] => '/' :: '>' :: X
       | _ :: _ => '>' :: (printList cs ++ ('<' :: '/' :: (name.toList ++ '>' :: X))))) := by
  cases cs <;> simp [printNode]

theorem printNode_head (ns name : String) (as : List Attr) (cs : List XmlTree) (X : List Char)
    (h : isNCName name = true) :
    ∃ c Y, printNode (.elem ns name as cs) ++ X = '<' :: c :: Y ∧ isNameStartChar c = true := by
  obtain ⟨c, q, hq, hc⟩ := ncname_cons (l := name.toList) h
  exact ⟨c, _, by rw [printNode_elem, hq]; rfl, hc⟩

theorem parse_fuel (n : Nat) :
    (∀ ns name as cs scope rest, WFNode (.elem ns name as cs) → size (.elem ns name as cs) ≤ n →
      element n scope (printNode (.elem ns name as cs) ++ rest) = .ok (.elem ns name as cs, rest)) ∧
    (∀ cs scope acc rest, WFList cs → textsNormal cs = true → LastNotText acc → sizeList cs ≤ n →
      content n scope acc (printList cs ++ '<' :: '/' :: rest) =
        .ok (acc ++ cs, '<' :: '/' :: rest)) := by
  induction n with
  | zero =>
    refine ⟨fun ns name as cs _ _ _ h => ?_, fun cs _ _ _ _ _ _ h => ?_⟩
    · simp [size] at h
    · have := sizeList_pos cs; omega
  | succ m ih =>
    refine ⟨fun ns name as cs scope rest hwf hn => ?_, fun cs scope acc rest hwl htn hacc hn => ?_⟩
    · obtain ⟨hname, hns, -, -, hattrs, -, htn, hwl⟩ := hwf
      simp only [size] at hn
      have hR := startRaws_ok ns as hns hattrs
      obtain ⟨scope', hrs⟩ := resolveStart_print scope ns name as hattrs
      have hsp : ∀ E, ((startRaws ns as).flatMap printRaw ++ E).head? = some ' ' := by
        intro E; simp [startRaws, printRaw]
      have hq : ∀ E, qname (name.toList ++ ((startRaws ns as).flatMap printRaw ++ E)) =
          some ((none, name.toList), (startRaws ns as).flatMap printRaw ++ E) := fun E =>
        qname_qtext (none, name.toList) _ ⟨hname, by simp⟩
          (by rw [hsp]; intro c hc; cases hc; decide)
      have ha : ∀ d E', (d = '/' ∨ d = '>') →
          attrs (((startRaws ns as).flatMap printRaw ++ d :: E').length + 1)
            ((startRaws ns as).flatMap printRaw ++ d :: E') = .ok (startRaws ns as, d :: E') :=
        fun d E' hd => attrs_print _ (d :: E') _ hR (by simpa using hd) (by have := length_printRaws (startRaws ns as); rw [List.length_append]; omega)
      cases cs with
      | nil =>
        rw [printNode_elem]
        simp only [List.cons_append, element.eq_2, hq, ha '/' _ (Or.inl rfl), hrs]
      | cons c cs =>
        rw [printNode_elem]
        simp only [List.cons_append, element.eq_2, hq, ha '>' _ (Or.inr rfl), hrs]
        rw [ih.2 (c :: cs) scope' [] _ hwl htn (by intro s h; simp at h) (by omega)]
        have hq2 := qname_qtext (none, name.toList) ('>' :: rest) ⟨hname, by simp⟩
          (by intro d hd; cases hd; decide)
        simp only [qtext] at hq2
        simp [hq2, skipWs_cons _ (show isWs '>' = false by decide)]
    · have hslash : isNameStartChar '/' = false := by decide
      cases cs with
      | nil =>
        simp only [printList, List.nil_append, content.eq_2, textRun_lt, pushText_nil]
        simp [hslash]
      | cons t ts =>
        simp only [WFList] at hwl
        obtain ⟨hwt, hwts⟩ := hwl
        cases t with
        | elem ns name as cs' =>
          simp only [textsNormal] at htn
          simp only [sizeList, size] at hn
          have hts := sizeList_pos ts
          obtain ⟨c, Y, hY, hc⟩ :=
            printNode_head ns name as cs' (printList ts ++ '<' :: '/' :: rest) hwt.1
          have he := ih.1 ns name as cs' scope (printList ts ++ '<' :: '/' :: rest) hwt
            (by simp only [size]; omega)
          rw [hY] at he
          simp only [printList, List.append_assoc]
          rw [hY]
          simp only [content.eq_2, textRun_lt, pushText_nil, hc, ite_true, he]
          rw [ih.2 ts scope _ rest hwts htn (lastNotText_elem _ _ _ _ _) (by omega)]
          simp
        | text s =>
          simp only [WFNode] at hwt
          have hs : s.toList ≠ [] := by
            intro h; simp [textsNormal, String.toList_eq_nil_iff.1 h] at htn
          have hlen := length_esc false s.toList
          cases ts with
          | nil =>
            simp only [printList, printNode, List.append_nil, content.eq_2]
            rw [textRun_esc _ _ _ (xmlText_chars hwt) (by simp; omega)]
            simp [pushText_last acc _ hacc hs, String.ofList_toList, hslash]
          | cons t2 ts2 =>
            cases t2 with
            | text => simp [textsNormal] at htn
            | elem ns name as cs' =>
              simp only [textsNormal, Bool.and_eq_true] at htn
              simp only [WFList] at hwts
              obtain ⟨hwe, hwts2⟩ := hwts
              simp only [sizeList, size] at hn
              have hts := sizeList_pos ts2
              obtain ⟨c, Y, hY, hc⟩ :=
                printNode_head ns name as cs' (printList ts2 ++ '<' :: '/' :: rest) hwe.1
              have he := ih.1 ns name as cs' scope (printList ts2 ++ '<' :: '/' :: rest) hwe
                (by simp only [size]; omega)
              rw [hY] at he
              simp only [printList, List.append_assoc]
              rw [hY, show printNode (.text s) = esc false s.toList by simp [printNode], content.eq_2, textRun_esc _ _ _ (xmlText_chars hwt) (by simp; omega)]
              simp only [pushText_last acc _ hacc hs, String.ofList_toList, hc, ite_true, he]
              rw [ih.2 ts2 scope _ rest hwts2 htn.2 (lastNotText_elem _ _ _ _ _) (by omega)]
              simp

/-! ## Documents -/

mutual
theorem size_le : (t : XmlTree) → size t ≤ (printNode t).length
  | .elem ns name as cs => by
    have := sizeList_le cs
    cases cs <;> simp [printNode, size, sizeList] at this ⊢ <;> omega
  | .text _ => by simp [size]
theorem sizeList_le : (cs : List XmlTree) → sizeList cs ≤ (printList cs).length + 1
  | [] => by simp [sizeList, printList]
  | t :: ts => by
    have := size_le t
    have := sizeList_le ts
    simp only [sizeList, printList, List.length_append]
    omega
end

theorem misc_elem (j : Nat) {c : Char} (Y : List Char) (hc : isNameStartChar c = true) :
    misc (j + 1) ('<' :: c :: Y) = .ok ('<' :: c :: Y) := by
  have h1 : (c == '!') = false := beq_false_of_ne (nsc_ne hc (by decide))
  have h2 : (c == '?') = false := beq_false_of_ne (nsc_ne hc (by decide))
  simp [misc, skipWs_cons _ (show isWs '<' = false by decide), h1, h2]

theorem document_print (t : XmlTree) (h : WFXml t) : document (printNode t) = .ok t := by
  cases t with
  | text => cases h
  | elem ns name as cs =>
    obtain ⟨c, Y, hY, hc⟩ := printNode_head ns name as cs [] h.1
    rw [List.append_nil] at hY
    have he := (parse_fuel ((printNode (.elem ns name as cs)).length + 1)).1 ns name as cs [] [] h
      (by have := size_le (.elem ns name as cs); omega)
    rw [List.append_nil, hY] at he
    have hq : (c == '?') = false := beq_false_of_ne (nsc_ne hc (by decide))
    rw [hY]
    simp only [document, xmlDecl, hq, Bool.false_eq_true, ite_false, misc_elem _ _ hc, he]
    rfl

/-- `parse` produces well-formed trees. -/
-- @tg: implements:: [[openspec:xml#XML Round Trip]]
theorem parse_wf {s : String} {t : XmlTree} (h : parse s = .ok t) : WFXml t := by
  unfold parse at h
  split at h
  · cases h
  · split at h
    · cases h; exact (wfXml_iff _).1 ‹_›
    · cases h

/-- Parsing the normal-form print of a well-formed tree returns the tree. -/
-- @tg: implements:: [[openspec:xml#XML Round Trip]]
theorem parse_print (t : XmlTree) (h : WFXml t) : parse (print t) = .ok t := by
  simp only [parse, print, String.toList_ofList, document_print t h, (wfXml_iff t).2 h, ite_true]

end Harel.Xml
