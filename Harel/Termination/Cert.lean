import Harel.Termination.Producers

/-!
# Termination certificates

A certificate ranks the internal events a chart's transitions raise so that every event a
microstep queues has a lower rank than the event the microstep processes. `check` decides
whether a certificate fits a chart; `certify` computes one by longest paths over the internal
causal graph and keeps it only if it checks.

What `check` asks of the chart:
- no eventless transitions (an eventless microstep is not driven by the queue);
- no transition handles `error.execution`, `error.communication` or a `done.state.<id>`
  (any microstep may queue them), nor an event that `<onentry>`, `<onexit>`, initial and history
  content, or `<finalize>` may queue;
- every transition body names the events it queues statically, and each of them that some
  transition handles has a rank below every event the transition matches.
-/

namespace Harel.Termination

open Harel.Core

variable {D : Datamodel}

section
variable (c : WFChart D)

/-- Some transition of the chart matches events named `n`. -/
def handles (n : String) : Bool :=
  (List.finRange c.n).any fun s => (c.state s).transitions.any fun tr => tr.matches (some n)

/-- Every transition of the chart satisfies `p`. -/
def allTrans (p : Transition D → Bool) : Bool :=
  (List.finRange c.n).all fun s => (c.state s).transitions.all p

end

/-- A termination certificate: a rank for each internal event name a transition body queues
that some transition handles. -/
structure TermCert where
  ranks : List (String × Nat)
deriving Repr, DecidableEq

namespace TermCert

variable (cert : TermCert)

/-- The highest rank, plus two: the rank of a handled event the certificate does not list. -/
def top : Nat := cert.ranks.foldl (fun m p => max m p.2) 0 + 2

/-- The rank of events named `n`: 0 when no transition handles them, otherwise their listed
rank plus one, or `top`. -/
def rank (c : WFChart D) (n : String) : Nat :=
  if handles c n then
    match cert.ranks.lookup n with
    | some r => r + 1
    | none => cert.top
  else 0

end TermCert

/-- Whether the names `ps` a block queues are all unhandled. -/
def deadAll (c : WFChart D) : Option (List String) → Bool
  | some ps => ps.all fun p => !handles c p
  | none => false

/-- Whether the events a transition body queues are each unhandled, or listed with a rank below
every listed event the transition matches. -/
def bodyOk (c : WFChart D) (cert : TermCert) (tr : Transition D) : Bool :=
  match actsProds tr.body with
  | none => false
  | some ps => ps.all fun p => !handles c p ||
      (cert.ranks.any (·.1 == p) &&
        cert.ranks.all fun q => !tr.matches (some q.1) || cert.rank c p < cert.rank c q.1)

/-- **The certificate check.** -/
def check (c : WFChart D) (cert : TermCert) : Bool :=
  allTrans c (fun tr => !tr.events.isEmpty) &&
  !handles c "error.execution" && !handles c "error.communication" &&
  (List.finRange c.n).all (fun s => !handles c ("done.state." ++ (c.state s).id)) &&
  (List.finRange c.n).all (fun s => (c.blocks s).all fun b => deadAll c (actsProds b)) &&
  allTrans c (bodyOk c cert)

/-! ## Computing a certificate -/

section
variable (c : WFChart D)

/-- The handled names a transition body queues, when known. -/
def bodyNames (tr : Transition D) : List String :=
  ((actsProds tr.body).getD []).filter (handles c)

/-- Every transition of the chart. -/
def transitions : List (Transition D) :=
  (List.finRange c.n).flatMap fun s => (c.state s).transitions

/-- The handled names transition bodies queue. -/
def internalNames : List String :=
  ((transitions c).flatMap (bodyNames c)).eraseDups

/-- One round of longest paths: an event's rank is one more than the highest rank of an event
a transition on it queues. -/
def relax (r : List (String × Nat)) : List (String × Nat) :=
  r.map fun p =>
    (p.1, (transitions c).foldl (fun m tr =>
      if tr.matches (some p.1) then
        (bodyNames c tr).foldl (fun m q => max m (((r.lookup q).getD 0) + 1)) m
      else m) 0)

/-- Ranks after `k` rounds. -/
def ranksAfter : Nat → List (String × Nat)
  | 0 => (internalNames c).map (·, 0)
  | k + 1 => relax c (ranksAfter k)

end

/-- **Certify a chart**: longest-path ranks over the internal causal graph, kept when they
check (they stop changing within as many rounds as there are names unless the graph has a
cycle). -/
-- @tg: implements:: [[openspec:termination#Termination Certificate]]
def certify (c : WFChart D) : Option TermCert :=
  let cert : TermCert := ⟨ranksAfter c ((internalNames c).length + 1)⟩
  if check c cert then some cert else none

theorem certify_check {c : WFChart D} {cert : TermCert} (h : certify c = some cert) :
    check c cert = true := by
  unfold certify at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    exact hc
  · cases h

end Harel.Termination
