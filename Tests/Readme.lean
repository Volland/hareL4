import Harel.Scxml
import Harel.Check
import Harel.Dsl

/-! The examples of `README.md`, compiled so the README stays true. Keep the two in step. -/

namespace ReadmeTests

open Harel.Core Harel.Check Harel.Native

-- An existing SCXML file becomes a Lean constant, checked well formed at compile time.
def order : WFChart Null := scxml_file% "scxml/order.scxml"

-- The events the environment may send.
def env : List (Event Null.Val) := [{ name := "pay" }, { name := "cancel" }]

-- The checker finds a certificate (the fuel and the exploration rounds) …
#guard (proveAlways .prose order env
  (fun s => !(inState order "paid" s && inState order "cancelled" s))).toOption == some ⟨1, 2⟩

-- … and the kernel checks it: an order is never both paid and cancelled.
theorem never_paid_and_cancelled :
    Always .prose order env fun s => !(inState order "paid" s && inState order "cancelled" s) :=
  invariant_sound (cert := ⟨1, 2⟩) (by decide +kernel)

/-- A chart in the `statechart` syntax, with typed data and a typed event payload. -/
statechart shop where
  event pay : {amount : Int}
  data total : Int := 0
  state idle where
    on pay [_event.data.amount > 0] / total := total + _event.data.amount → paid
  final paid

-- Declared with the chart, checked by the kernel:
example : ChartOk shop.sig shop := shop.typed
example := shop.roundTrip

end ReadmeTests
