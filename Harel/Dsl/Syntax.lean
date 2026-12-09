import Lean

/-!
# `statechart` syntax

The grammar follows SCXML's structure. Every keyword but `statechart` is non-reserved, so
`state`, `final`, `on` and the others stay ordinary identifiers outside a chart.

```
statechart order where
  event pay : {amount : Int}
  data total : Int := 0
  initial idle
  state idle where
    entry / log "waiting"
    on pay [_event.data.amount > 0] / total := total + _event.data.amount → paid
  final paid
```

- Chart items: `event`, `data`, `initial`, `state`, `parallel`, `final`.
- State items: `state`, `parallel`, `final`, `history`, `initial`, `data`, `entry`, `exit`,
  `on` and `always` (an eventless transition); `final` takes `entry`, `exit` and `data`.
- A transition is `[internal] on <event>… [<cond>] / <action>; … → <target>…`; each part after the
  events is optional. `->` may stand for `→`.
- Actions: `raise e`, `log x`, `l := x`, `send e [to x] [after x] [with k := x, …]`,
  `cancel x`, `if x then … elif x then … else … end`.
- Expressions are Native expressions: names, `_event.data.f`, numbers, strings, `true`, `false`,
  `null`, lists, records `{k: x}`, `e[i]`, `e.f`, `In("s")`, `len(x)`, and the operators
  `||`, `&&`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `in`, `+`, `-`, `*`, `/`, `%`, prefix `!` and `-`.
- Types: `Int`, `Bool`, `String`, `Null`, `Any`, `Never`, `List τ`, `Option τ`, `{f : τ, …}`.

Items of a block start in the same column, deeper than the line that opens the block.
-/

namespace Harel.Dsl

/-! ## Types -/

declare_syntax_cat harel_ty

syntax:max (name := tyName) ident : harel_ty
syntax:arg (name := tyApp) ident (colGt harel_ty:max) : harel_ty
syntax:max (name := tyRecord) "{" sepBy(ident " : " harel_ty, ", ") "}" : harel_ty
syntax:max (name := tyParen) "(" harel_ty ")" : harel_ty

/-! ## Expressions -/

declare_syntax_cat harel_expr

syntax:max (name := eNum) num : harel_expr
syntax:max (name := eStr) str : harel_expr
syntax:max (name := eName) ident : harel_expr
syntax:max (name := eCall) ident noWs "(" harel_expr,* ")" : harel_expr
syntax:max (name := eList) "[" harel_expr,* "]" : harel_expr
syntax harelField := ident ": " harel_expr
syntax:max (name := eRecord) "{" sepBy(harelField, ", ") "}" : harel_expr
syntax:max (name := eParen) "(" harel_expr ")" : harel_expr
syntax:max (name := eIndex) harel_expr:max noWs "[" harel_expr "]" : harel_expr
syntax:max (name := eField) harel_expr:max noWs "." noWs ident : harel_expr
syntax:70 (name := eNot) "!" harel_expr:70 : harel_expr
syntax:70 (name := eNeg) "-" harel_expr:70 : harel_expr
syntax:60 (name := eMul) harel_expr:60 " * " harel_expr:61 : harel_expr
syntax:60 (name := eDiv) harel_expr:60 " / " harel_expr:61 : harel_expr
syntax:60 (name := eMod) harel_expr:60 " % " harel_expr:61 : harel_expr
syntax:50 (name := eAdd) harel_expr:50 " + " harel_expr:51 : harel_expr
syntax:50 (name := eSub) harel_expr:50 " - " harel_expr:51 : harel_expr
syntax:40 (name := eLt) harel_expr:40 " < " harel_expr:41 : harel_expr
syntax:40 (name := eLe) harel_expr:40 " <= " harel_expr:41 : harel_expr
syntax:40 (name := eGt) harel_expr:40 " > " harel_expr:41 : harel_expr
syntax:40 (name := eGe) harel_expr:40 " >= " harel_expr:41 : harel_expr
syntax:40 (name := eIn) harel_expr:40 " in " harel_expr:41 : harel_expr
syntax:30 (name := eEq) harel_expr:30 " == " harel_expr:31 : harel_expr
syntax:30 (name := eNe) harel_expr:30 " != " harel_expr:31 : harel_expr
syntax:20 (name := eAnd) harel_expr:20 " && " harel_expr:21 : harel_expr
syntax:10 (name := eOr) harel_expr:10 " || " harel_expr:11 : harel_expr

/-! ## Actions -/

/-- An event name: a dotted identifier, a string (for descriptors such as `"error.*"`), or `*`. -/
syntax harelEvent := ident <|> str <|> "*"
syntax harelArrow := " → " <|> " -> "
syntax harelParam := ident " := " harel_expr

declare_syntax_cat harel_act (behavior := both)

syntax harelElif := &"elif " harel_expr " then " sepBy1(harel_act, "; ")

syntax (name := actRaise) &"raise " harelEvent : harel_act
syntax (name := actLog) &"log " harel_expr : harel_act
syntax (name := actAssign) harel_expr " := " harel_expr : harel_act
syntax (name := actSend) &"send " harelEvent (&" to " harel_expr)? (&" after " harel_expr)?
  (" with " sepBy1(harelParam, ", "))? : harel_act
syntax (name := actCancel) &"cancel " harel_expr : harel_act
syntax (name := actIf) "if " harel_expr " then " sepBy1(harel_act, "; ") harelElif*
  (" else " sepBy1(harel_act, "; "))? " end" : harel_act

/-! ## Items -/

declare_syntax_cat harel_item (behavior := symbol)

syntax (name := itemEvent) &"event " harelEvent " : " harel_ty : harel_item
syntax (name := itemData) &"data " ident (" : " harel_ty)? (" := " harel_expr)? : harel_item
syntax (name := itemInitial) &"initial " (colGt ident)+ : harel_item
syntax (name := itemState) &"state " ident (" where" many1Indent(harel_item))? : harel_item
syntax (name := itemParallel) &"parallel " ident " where" many1Indent(harel_item) : harel_item
syntax (name := itemFinal) &"final " ident (" where" many1Indent(harel_item))? : harel_item
syntax (name := itemHistory) (&"deep ")? &"history " ident harelArrow (colGt ident)+ : harel_item
syntax (name := itemEntry) &"entry " " / " sepBy1(harel_act, "; ") : harel_item
syntax (name := itemExit) &"exit " " / " sepBy1(harel_act, "; ") : harel_item
syntax (name := itemOn) (&"internal ")? &"on " (colGt harelEvent)+ (" [" harel_expr "]")?
  (" / " sepBy1(harel_act, "; "))? (harelArrow (colGt ident)+)? : harel_item
syntax (name := itemAlways) (&"internal ")? &"always" (" [" harel_expr "]")?
  (" / " sepBy1(harel_act, "; "))? (harelArrow (colGt ident)+)? : harel_item

/-- `statechart name where items`: a typed `WFChart Native` named `name`, with its signature
`name.sig`, its typing theorem `name.typed` and its SCXML round trip `name.roundTrip`. -/
syntax (name := statechartCmd) (docComment)? "statechart " ident " where" many1Indent(harel_item) : command

end Harel.Dsl
