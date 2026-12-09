import Harel.Native.Typing
import Harel.Core.Invariant
import Harel.Core.Run

/-!
# Typed charts

A typed chart declares a `Sig`: the types of its data items and, for event descriptors, the type
of the data their events carry (`pay : {amount : int}`). An event *conforms* when its data has
the type of every declared descriptor that matches its name. The typing rules for executable
content (`actOk`), transitions (`transOk`, which types `_event.data` by the signatures of the
transition's descriptors), `<data>`, `<invoke>` and `<donedata>` make up the judgement
`ChartOk T c`; `check T c` decides it (`Typing.check_iff`).

Every event the chart can raise or send with a declared name must carry data of the declared
type, and so must the platform's own events: `error.execution` (`{kind, message}`),
`error.communication` (`{kind}`) and `done.state.<id>`, which may also come without data.
-/

namespace Harel.Native

open Harel.Core

/-- The static types a chart declares: the types of data items, and for event descriptors the
type of the data their events carry. A data item without a declared type cannot be used by
typed content. -/
structure Sig where
  data : List (String × Ty) := []
  events : List (String × Ty) := []

/-- A payload, statically: none, a constant (inline text), or a value of a type. -/
inductive PTy where
  | none
  | const (v : Value)
  | ty (τ : Ty)

/-- Whether every payload described has type `τ` (an absent payload reads as `null`). -/
def PTy.fits : PTy → Ty → Bool
  | .none, τ => τ.admits .null
  | .const v, τ => τ.admits v
  | .ty π, τ => π.sub τ

/-- Events named `n` with this payload conform to every declared signature. -/
def Sig.fitsName (T : Sig) (n : String) (p : PTy) : Bool :=
  T.events.all fun d => !descMatches d.1 n || p.fits d.2

/-- Events of any name with this payload conform to every declared signature. -/
def Sig.fitsAll (T : Sig) (p : PTy) : Bool :=
  T.events.all fun d => p.fits d.2

/-- The data of `error.execution`. -/
def errorTy : Ty := .record [("kind", .str), ("message", .str)]

/-- The data of `error.communication`. -/
def commTy : Ty := .record [("kind", .str)]

/-- The type of `_event.data` in a transition on the descriptors `events`: the signature of
each, joined; `none` (no event known) for an eventless transition. -/
def transRho (T : Sig) (events : List String) : Option Ty :=
  if events.isEmpty then none
  else some (Ty.joinAll (events.map fun d => (lookupTy d T.events).getD .any))

section
variable (Γ : List (String × Ty)) (ρ : Option Ty)

def exprOk (e : Expr) : Bool := (exprTy Γ ρ e).isSome

/-- A string attribute given literally or as a string expression. -/
def strOk : LitOrExpr Native → Bool
  | .lit _ => true
  | .expr e => (exprTy Γ ρ e).any (·.sub .str)

/-- An `idlocation` must accept a string. -/
def idOk : IdSpec Native → Bool
  | .loc l => (locAssignTy Γ ρ l).any (Ty.str.sub ·)
  | _ => true

def contentTy : Content Native → Option PTy
  | .expr e => (exprTy Γ ρ e).map .ty
  | .text t => some (.const (contentValue t))
  | .markup m => some (.const (contentValue (markupText m)))

/-- The names and types of a `namelist`. -/
def namesTy : List Loc → Option (List (String × Ty))
  | [] => some []
  | l :: ls => (locReadTy Γ ρ l).bind fun τ => (namesTy ls).map ((Native.locName l, τ) :: ·)

/-- The names and types of `<param>`s. -/
def paramsTy : List (Param Native) → Option (List (String × Ty))
  | [] => some []
  | p :: ps =>
    (match p.value with
     | .inl e => exprTy Γ ρ e
     | .inr l => locReadTy Γ ρ l).bind fun τ => (paramsTy ps).map ((p.name, τ) :: ·)

/-- The payload of a `<send>`, `<invoke>` or `<donedata>`: its content, or the record of its
namelist and params, whose names must differ. -/
def payloadTy (namelist : List Loc) (params : List (Param Native))
    (content : Option (Content Native)) : Option PTy :=
  match content with
  | some ct => contentTy Γ ρ ct
  | none =>
    if namelist.isEmpty && params.isEmpty then some .none
    else (namesTy Γ ρ namelist).bind fun nl => (paramsTy Γ ρ params).bind fun ps =>
      if keysNodup ((nl ++ ps).map (·.1)) then some (.ty (.record (nl ++ ps))) else none

end

/-- `<send>`: string attributes, an `idlocation` accepting strings, and a payload that conforms
to the signatures of the event's name (of every signature when the name is computed). -/
def sendOk (T : Sig) (Γ : List (String × Ty)) (ρ : Option Ty) (s : Send Native) : Bool :=
  s.event.all (strOk Γ ρ) && s.target.all (strOk Γ ρ) && s.type.all (strOk Γ ρ) &&
    s.delay.all (strOk Γ ρ) && idOk Γ ρ s.id &&
    match payloadTy Γ ρ s.namelist s.params s.content with
    | none => false
    | some p =>
      match s.event with
      | some (.expr _) => T.fitsAll p
      | some (.lit n) => T.fitsName n p
      | none => T.fitsName "" p

mutual
/-- The typing rule of an action. -/
def actOk (T : Sig) (Γ : List (String × Ty)) (ρ : Option Ty) : Action Native → Bool
  | .raise n => T.fitsName n .none
  | .log _ e => e.all (exprOk Γ ρ)
  | .assign l c => (locAssignTy Γ ρ l).any fun τ => (contentTy Γ ρ c).any (·.fits τ)
  | .script e => exprOk Γ ρ e
  | .cond cl => clausesOk T Γ ρ cl
  | .foreach arr item index body =>
    (match exprTy Γ ρ arr with
     | some (.list σ) =>
       (locAssignTy Γ ρ item).any (σ.sub ·) &&
         index.all fun l => (locAssignTy Γ ρ l).any (Ty.int.sub ·)
     | _ => false) && actsOk T Γ ρ body
  | .send s => sendOk T Γ ρ s
  | .cancel x => strOk Γ ρ x
  | .foreign _ => true
/-- Every action of a block is well-typed. -/
def actsOk (T : Sig) (Γ : List (String × Ty)) (ρ : Option Ty) : List (Action Native) → Bool
  | [] => true
  | a :: as => actOk T Γ ρ a && actsOk T Γ ρ as
/-- Conditions are Booleans and bodies are well-typed. -/
def clausesOk (T : Sig) (Γ : List (String × Ty)) (ρ : Option Ty) : List (Clause Native) → Bool
  | [] => true
  | .mk g body :: cs =>
    g.all (fun g => (exprTy Γ ρ g).any (·.sub .bool)) && actsOk T Γ ρ body && clausesOk T Γ ρ cs
end

/-- A transition: its condition is a Boolean and its body well-typed, with `_event.data` typed by
the signatures of its descriptors. -/
def transOk (T : Sig) (tr : Transition Native) : Bool :=
  let ρ := transRho T tr.events
  tr.cond.all (fun g => (exprTy T.data ρ g).any (·.sub .bool)) && actsOk T T.data ρ tr.body

/-- A `<data>` item: its initial value has its declared type; one without an initial value is
`null` until set. -/
def dataOk (T : Sig) (d : DataDecl Native) : Bool :=
  let init : Option (Option PTy) :=
    match d.expr, d.content with
    | some e, _ => some ((exprTy T.data none e).map .ty)
    | none, some ct => some (contentTy T.data none ct)
    | none, none => none
  match lookupTy d.id T.data, init with
  | some τ, some p => p.any (·.fits τ)
  | some τ, none => τ.admits .null
  | none, some p => p.isSome
  | none, none => true

/-- An `<invoke>`: its attributes, payload and content are well-typed, and so is `<finalize>`. -/
def invokeOk (T : Sig) (inv : Invoke Native) : Bool :=
  inv.type.all (strOk T.data none) && inv.src.all (strOk T.data none) && idOk T.data none inv.id &&
    (payloadTy T.data none inv.namelist inv.params none).isSome &&
    (match inv.content with
     | none => true
     | some (.markup _) => true
     | some ct => (contentTy T.data none ct).isSome) &&
    actsOk T T.data none inv.finalize

/-- The `<donedata>` of a final child of the state `id`: its payload conforms to the signatures
of `done.state.<id>`. -/
def doneOk (T : Sig) (id : String) : Option (DoneData Native) → Bool
  | none => true
  | some dd => (payloadTy T.data none [] dd.params dd.content).any (T.fitsName ("done.state." ++ id))

/-- **The typing judgement of a chart.** -/
-- @tg: implements:: [[openspec:native-datamodel#Static Type System]]
-- @tg: implements:: [[openspec:native-datamodel#Typed Event Payloads]]
structure ChartOk (T : Sig) (c : WFChart Native) : Prop where
  /-- `error.execution` and `error.communication` conform to their signatures. -/
  errors : T.fitsName "error.execution" (.ty errorTy) = true
  comm : T.fitsName "error.communication" (.ty commTy) = true
  /-- A `done.state` event may come without data. -/
  doneNull : ∀ s : Fin c.n, T.fitsName ("done.state." ++ (c.state s).id) .none = true
  blocks : ∀ s : Fin c.n, ∀ b ∈ c.blocks s, actsOk T T.data none b = true
  trans : ∀ s : Fin c.n, ∀ tr ∈ (c.state s).transitions, transOk T tr = true
  data : ∀ s : Fin c.n, ∀ d ∈ (c.state s).data, dataOk T d = true
  invokes : ∀ s : Fin c.n, ∀ inv ∈ (c.state s).invokes, invokeOk T inv = true
  done : ∀ s p : Fin c.n, c.parent s = some p → doneOk T (c.state p).id (c.state s).donedata = true
  donedata : ∀ s : Fin c.n, ∀ dd, (c.state s).donedata = some dd →
    (payloadTy T.data none [] dd.params dd.content).isSome = true

/-- **The type checker.** -/
def check (T : Sig) (c : WFChart Native) : Bool :=
  T.fitsName "error.execution" (.ty errorTy) && T.fitsName "error.communication" (.ty commTy) &&
    (List.finRange c.n).all fun s =>
      T.fitsName ("done.state." ++ (c.state s).id) .none &&
      (c.blocks s).all (actsOk T T.data none) &&
      (c.state s).transitions.all (transOk T) &&
      (c.state s).data.all (dataOk T) &&
      (c.state s).invokes.all (invokeOk T) &&
      (match c.parent s with
       | some p => doneOk T (c.state p).id (c.state s).donedata
       | none => true) &&
      (match (c.state s).donedata with
       | some dd => (payloadTy T.data none [] dd.params dd.content).isSome
       | none => true)

namespace Typing

/-- The checker decides the typing judgement. -/
-- @tg: implements:: [[openspec:native-datamodel#Static Type System]]
theorem check_iff (T : Sig) (c : WFChart Native) : check T c = true ↔ ChartOk T c := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨⟨he, hc⟩, h⟩
    refine ⟨he, hc, fun s => (h s).1.1.1.1.1.1, fun s => (h s).1.1.1.1.1.2,
      fun s => (h s).1.1.1.1.2, fun s => (h s).1.1.1.2, fun s => (h s).1.1.2,
      fun s p hp => ?_, fun s dd hd => ?_⟩
    · have := (h s).1.2; rw [hp] at this; exact this
    · have := (h s).2; rw [hd] at this; exact this
  · intro hc
    refine ⟨⟨hc.errors, hc.comm⟩, fun s => ⟨⟨⟨⟨⟨⟨hc.doneNull s, hc.blocks s⟩, hc.trans s⟩,
      hc.data s⟩, hc.invokes s⟩, ?_⟩, ?_⟩⟩
    · cases hp : c.parent s with
      | none => rfl
      | some p => exact hc.done s p hp
    · cases hd : (c.state s).donedata with
      | none => rfl
      | some dd => exact hc.donedata s dd hd

end Typing

end Harel.Native
