import Harel.Scxml.RoundTrip

/-!
# Deciding exportability

`Harel.Scxml.parse_print` proves that a chart comes back from its SCXML text when it is
`Exportable`. `Exportable` is a proposition about XML text and the canonical order of
extensions, not a decidable one in general. The charts the `statechart` DSL writes carry no
extensions and no inline markup, and for those `exportable` decides a sufficient condition;
`exportable_sound` turns its verdict into `Exportable`, so `parse_print` applies with a proof
the kernel checks by evaluation.
-/

namespace Harel.Dsl

open Harel.Core Harel.Scxml

variable {D : Datamodel} [DmCodec D]

/-- A string of XML characters. -/
def txt (s : String) : Bool := Harel.Xml.isXmlText s

/-- A literal-or-expression attribute in XML characters. -/
def litB : Option (LitOrExpr D) → Bool
  | none => true
  | some (.lit s) => txt s
  | some (.expr e) => txt (pE e)

/-- An `id` or `idlocation` in XML characters. -/
def idB : IdSpec D → Bool
  | .none => true
  | .lit s => txt s
  | .loc l => txt (pL l)

/-- `<content>` given by an expression or text (no inline markup). -/
def contentB : Content D → Bool
  | .expr e => txt (pE e)
  | .text s => txt s
  | .markup _ => false

/-- `<param>` without extensions. -/
def paramB (p : Param D) : Bool :=
  txt p.name && (match p.value with | .inl e => txt (pE e) | .inr l => txt (pL l)) &&
    p.extensions.isEmpty

/-- `<send>` without extensions. -/
def sendB (s : Send D) : Bool :=
  litB s.event && litB s.target && litB s.type && idB s.id && litB s.delay &&
    s.namelist.all (fun l => isToken (pL l)) && s.params.all paramB && s.content.all contentB &&
    s.extensions.isEmpty

mutual
/-- Executable content without foreign elements or inline markup. -/
def actB : Action D → Bool
  | .raise e => txt e
  | .log l e => l.all txt && e.all (fun x => txt (pE x))
  | .assign l (.expr e) => txt (pL l) && txt (pE e)
  | .assign _ _ => false
  | .script e => txt (pE e)
  | .cond [] => false
  | .cond (.mk g b :: cs) => g.all (fun x => txt (pE x)) && actsB b && clausesB cs
  | .foreach a i x b => txt (pE a) && txt (pL i) && x.all (fun y => txt (pL y)) && actsB b
  | .send s => sendB s
  | .cancel s => litB (some s)
  | .foreign _ => false
/-- A block of `actB` content. -/
def actsB : List (Action D) → Bool
  | [] => true
  | a :: as => actB a && actsB as
/-- `<if>` clauses after the first. -/
def clausesB : List (Clause D) → Bool
  | [] => true
  | .mk g b :: cs => g.all (fun x => txt (pE x)) && actsB b && clausesB cs
end

/-- `<transition>` without extensions. -/
def transitionB (t : Transition D) : Bool :=
  t.events.all isToken && t.cond.all (fun x => txt (pE x)) && t.targets.all isToken &&
    actsB t.body && t.extensions.isEmpty

/-- `<data>` without extensions or inline markup. -/
def dataB (d : DataDecl D) : Bool :=
  txt d.id && d.expr.all (fun x => txt (pE x)) && d.src.all txt &&
    (match d.content with
     | none => true
     | some (.text s) => s != "" && txt s
     | some (.expr e) => txt (pE e)
     | some (.markup _) => false) &&
    d.extensions.isEmpty

/-- `<donedata>` without inline markup. -/
def doneB (d : DoneData D) : Bool := d.content.all contentB && d.params.all paramB

/-- `<invoke>` without extensions or inline markup. -/
def invokeB (v : Invoke D) : Bool :=
  litB v.type && litB v.src && idB v.id && v.namelist.all (fun l => isToken (pL l)) &&
    v.params.all paramB && v.content.all contentB && actsB v.finalize && v.extensions.isEmpty

/-- An `initial` attribute or an `<initial>` child without extensions. -/
def initialB (k : Kind) : Option (Initial D) → Bool
  | none => true
  | some (.attr ts) => ts.all isToken && !k.isHistory
  | some (.elem ts b xs) => ts.all isToken && actsB b && xs.isEmpty

mutual
/-- A state without extensions, with its descendants. -/
def stateB : State D → Bool
  | .mk id k ini ts en ex cs ds is dd xs =>
    txt id && initialB k ini && ts.all transitionB && en.all actsB && ex.all actsB &&
      ds.all dataB && is.all invokeB && dd.all doneB && xs.isEmpty && statesB cs
/-- States without extensions. -/
def statesB : List (State D) → Bool
  | [] => true
  | s :: ss => stateB s && statesB ss
end

/-- **A decidable sufficient condition for `Exportable`**: no extensions, no inline markup, and
every string in XML characters, every token list in tokens. -/
-- @tg: implements:: [[openspec:authoring#Surfaces Agree]]
def exportable (c : Chart D) : Bool :=
  c.name.all txt && c.initial.all isToken &&
    (decide (c.variant = .prose) || decide (c.variant = .appendixD)) &&
    c.data.all dataB && c.script.all (fun x => txt (pE x)) && statesB c.states &&
    c.extensions.isEmpty && txt (DmCodec.name D)

/-! ## Soundness -/

theorem txt_ok {s : String} (h : txt s = true) : Txt s := h

theorem nil_of_isEmpty {α : Type} {xs : List α} (h : xs.isEmpty = true) : xs = [] :=
  List.isEmpty_iff.mp h

theorem extsOk_of_isEmpty {n : Nat} {xs : List Extension} (h : xs.isEmpty = true) : ExtsOk n xs := by
  rw [nil_of_isEmpty h]; exact extsOk_nil n

theorem opt_all {α : Type} {p : α → Bool} {o : Option α} (h : o.all p = true) : ∀ x ∈ o, p x = true := by
  intro x hx
  cases o with
  | none => cases hx
  | some y => cases hx; simpa using h

theorem litB_ok : ∀ (o : Option (LitOrExpr D)), litB o = true → LitTxt o
  | none, _ => trivial
  | some (.lit _), h => h
  | some (.expr _), h => h

theorem idB_ok : ∀ (i : IdSpec D), idB i = true → IdTxt i
  | .none, _ => trivial
  | .lit _, h => h
  | .loc _, h => h

theorem contentB_ok : ∀ (c : Content D), contentB c = true → ContentOk c
  | .expr _, h => h
  | .text _, h => h
  | .markup _, h => by simp [contentB] at h

theorem paramB_ok (p : Param D) (h : paramB p = true) : ParamOk p := by
  obtain ⟨name, value, xs⟩ := p
  simp only [paramB, Bool.and_eq_true] at h
  obtain ⟨⟨hn, hv⟩, hx⟩ := h
  refine ⟨hn, ?_, extsOk_of_isEmpty hx⟩
  cases value with
  | inl e => exact hv
  | inr l => exact hv

theorem sendB_ok (s : Send D) (h : sendB s = true) : SendOk s := by
  simp only [sendB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨he, ht⟩, hy⟩, hi⟩, hd⟩, hn⟩, hp⟩, hc⟩, hx⟩ := h
  exact ⟨litB_ok _ he, litB_ok _ ht, litB_ok _ hy, idB_ok _ hi, litB_ok _ hd, hn,
    fun p hp' => paramB_ok p (hp p hp'), fun c hc' => contentB_ok c (opt_all hc c hc'),
    extsOk_of_isEmpty hx⟩

mutual
theorem actB_ok : (a : Action D) → actB a = true → ActionOk a
  | .raise _, h => h
  | .log l e, h => by
    simp only [actB, Bool.and_eq_true] at h
    exact ⟨fun s hs => opt_all h.1 s hs, fun x hx => opt_all h.2 x hx⟩
  | .assign _ (.expr _), h => by
    simp only [actB, Bool.and_eq_true] at h
    exact ⟨h.1, h.2⟩
  | .assign _ (.text _), h => by simp [actB] at h
  | .assign _ (.markup _), h => by simp [actB] at h
  | .script _, h => h
  | .cond [], h => by simp [actB] at h
  | .cond (.mk g b :: cs), h => by
    simp only [actB, Bool.and_eq_true] at h
    exact ⟨fun x hx => opt_all h.1.1 x hx, actsB_ok b h.1.2, clausesB_ok cs h.2⟩
  | .foreach a i x b, h => by
    simp only [actB, Bool.and_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, fun y hy => opt_all h.1.2 y hy, actsB_ok b h.2⟩
  | .send s, h => sendB_ok s h
  | .cancel s, h => litB_ok (some s) h
  | .foreign _, h => by simp [actB] at h
theorem actsB_ok : (as : List (Action D)) → actsB as = true → ActionsOk as
  | [], _ => trivial
  | a :: as, h => by
    simp only [actsB, Bool.and_eq_true] at h
    exact ⟨actB_ok a h.1, actsB_ok as h.2⟩
theorem clausesB_ok : (cs : List (Clause D)) → clausesB cs = true → ClausesOk cs
  | [], _ => trivial
  | .mk g b :: cs, h => by
    simp only [clausesB, Bool.and_eq_true] at h
    exact ⟨fun x hx => opt_all h.1.1 x hx, actsB_ok b h.1.2, clausesB_ok cs h.2⟩
end

theorem transitionB_ok (t : Transition D) (h : transitionB t = true) : Harel.Scxml.TransitionOk t := by
  simp only [transitionB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨he, hc⟩, ht⟩, hb⟩, hx⟩ := h
  have hx' := nil_of_isEmpty hx
  exact ⟨he, fun x hx => opt_all hc x hx, ht, actsB_ok _ hb, by simp [hx'],
    by simp [hx', extAttrs, Harel.Xml.attrKeys]⟩

theorem dataB_ok (d : DataDecl D) (h : dataB d = true) : DataOk d := by
  obtain ⟨id, expr, src, content, xs⟩ := d
  simp only [dataB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hi, he⟩, hs⟩, hc⟩, hx⟩ := h
  have hx' := nil_of_isEmpty hx
  refine ⟨hi, fun x hx => opt_all he x hx, fun x hx => opt_all hs x hx, ?_, ?_, by simp [hx']⟩
  · rcases content with _ | ⟨e⟩ | ⟨s⟩ | ⟨m⟩
    · trivial
    · exact hc
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      exact ⟨hc.1, hc.2⟩
    · simp at hc
  · simp only [hx']; exact extsOk_nil _

theorem doneB_ok (d : DoneData D) (h : doneB d = true) : DoneDataOk d := by
  simp only [doneB, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun c hc => contentB_ok c (opt_all h.1 c hc), fun p hp => paramB_ok p (h.2 p hp)⟩

theorem invokeB_ok (v : Invoke D) (h : invokeB v = true) : InvokeOk v := by
  simp only [invokeB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hy, hs⟩, hi⟩, hn⟩, hp⟩, hc⟩, hf⟩, hx⟩ := h
  exact ⟨litB_ok _ hy, litB_ok _ hs, idB_ok _ hi, hn, fun p hp' => paramB_ok p (hp p hp'),
    fun c hc' => contentB_ok c (opt_all hc c hc'), actsB_ok _ hf, extsOk_of_isEmpty hx⟩

theorem initialB_ok (k : Kind) : (ini : Option (Initial D)) → initialB k ini = true → InitialOk k ini
  | none, _ => trivial
  | some (.attr ts), h => by
    simp only [initialB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1, fun d hd => ?_⟩
    subst hd; simp [Kind.isHistory] at h
  | some (.elem ts b xs), h => by
    simp only [initialB, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1.1, actsB_ok b h.1.2, extsOk_of_isEmpty h.2⟩

mutual
theorem stateB_ok : (s : State D) → stateB s = true → Harel.Scxml.StateOk s
  | .mk id k ini ts en ex cs ds is dd xs, h => by
    simp only [stateB, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hini⟩, hts⟩, hen⟩, hex⟩, hds⟩, his⟩, hdd⟩, hx⟩, hcs⟩ := h
    unfold Harel.Scxml.StateOk
    exact ⟨⟨hi, initialB_ok k ini hini, fun t ht => transitionB_ok t (hts t ht),
      fun b hb => actsB_ok b (hen b hb), fun b hb => actsB_ok b (hex b hb),
      fun d hd => dataB_ok d (hds d hd), fun v hv => invokeB_ok v (his v hv),
      fun d hd => doneB_ok d (opt_all hdd d hd), extsOk_of_isEmpty hx⟩, statesB_ok cs hcs⟩
theorem statesB_ok : (ss : List (State D)) → statesB ss = true → StatesOk ss
  | [], _ => by unfold StatesOk; trivial
  | s :: ss, h => by
    simp only [statesB, Bool.and_eq_true] at h
    unfold StatesOk
    exact ⟨stateB_ok s h.1, statesB_ok ss h.2⟩
end

/-- `exportable` is sound for `Exportable`. -/
-- @tg: implements:: [[openspec:authoring#Surfaces Agree]]
theorem exportable_sound (c : Chart D) (h : exportable c = true) : Exportable c := by
  simp only [exportable, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hn, hi⟩, hv⟩, hd⟩, hs⟩, hst⟩, hx⟩, hdm⟩ := h
  exact ⟨fun s hs' => opt_all hn s hs', hi, hv, fun d hd' => dataB_ok d (hd d hd'),
    fun e he => opt_all hs e he, statesB_ok _ hst, extsOk_of_isEmpty hx, hdm⟩

/-- **A chart that `exportable` accepts comes back from its SCXML text.** -/
-- @tg: implements:: [[openspec:authoring#Surfaces Agree]]
theorem parse_print_of_exportable [LawfulDmCodec D] (c : Chart D) (h : exportable c = true) :
    parse (D := D) (print c) = .ok c :=
  parse_print c (exportable_sound c h)

end Harel.Dsl
