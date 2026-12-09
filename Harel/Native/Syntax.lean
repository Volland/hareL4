import Harel.Native.Value

/-!
# Native syntax

Expressions are written in a small ECMAScript-like syntax:

- literals: integers, strings in single or double quotes, `true`, `false`, `null`, lists
  `[e, ...]` and records `{'k': e, ...}` (keys quoted or bare);
- names: data items, and the system variables `_event`, `_sessionid`, `_name`, `_ioprocessors`;
- access: `e.f`, `e[i]` (list position or record key);
- calls: `In('id')`, `len(e)`, `concat(a, b)`, `startsWith(s, p)`;
- operators, loosest first: `||`; `&&`; `==` `!=` (also written `===` `!==`); `<` `<=` `>` `>=`
  `in`; `+` `-`; `*` `/` `%`; prefix `!` `-`.

Lexing and parsing take fuel bounded by the input's length, so both are total.
-/

namespace Harel.Native

/-- A token. -/
inductive Tok where
  | num (n : Nat)
  | str (s : String)
  | ident (s : String)
  | sym (s : String)
deriving BEq, Repr, Inhabited

/-- A Native expression. -/
inductive Ast where
  | lit (v : Value)
  | var (name : String)
  | field (e : Ast) (f : String)
  | index (e : Ast) (i : Ast)
  | call (f : String) (args : List Ast)
  | list (es : List Ast)
  | record (fs : List (String × Ast))
  | un (op : String) (e : Ast)
  | bin (op : String) (a b : Ast)
deriving Repr, Inhabited

/-- Symbols, longest first. -/
def symbols : List String :=
  ["===", "!==", "==", "!=", "<=", ">=", "&&", "||", "(", ")", "[", "]", "{", "}", ",", ".", ":",
   "+", "-", "*", "/", "%", "<", ">", "!"]

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_' || c == '$'
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$'

/-- The symbol `cs` starts with, if any. -/
def symbolAt (cs : List Char) : Option String :=
  symbols.find? fun s => s.toList.isPrefixOf cs

/-- The rest of a quoted string after its opening quote `q`: its text and what follows. -/
def lexString (q : Char) : List Char → String → Except String (String × List Char)
  | [], _ => .error "unterminated string"
  | '\\' :: c :: cs, acc =>
    lexString q cs (acc.push (match c with | 'n' => '\n' | 't' => '\t' | c => c))
  | c :: cs, acc => if c == q then .ok (acc, cs) else lexString q cs (acc.push c)

/-- The tokens of `cs`, with fuel at least its length. -/
def lexF : Nat → List Char → Except String (List Tok)
  | 0, _ => .error "expression too long"
  | _ + 1, [] => .ok []
  | f + 1, c :: cs =>
    if c.isWhitespace then lexF f cs
    else if c.isDigit then
      let ds := (c :: cs).takeWhile Char.isDigit
      let n := ds.foldl (fun a d => 10 * a + (d.toNat - '0'.toNat)) 0
      (Tok.num n :: ·) <$> lexF f ((c :: cs).dropWhile Char.isDigit)
    else if isIdStart c then
      let w := (c :: cs).takeWhile isIdChar
      (Tok.ident (String.ofList w) :: ·) <$> lexF f ((c :: cs).dropWhile isIdChar)
    else if c == '\'' || c == '"' then do
      let (s, rest) ← lexString c cs ""
      (Tok.str s :: ·) <$> lexF f rest
    else match symbolAt (c :: cs) with
      | some s => (Tok.sym s :: ·) <$> lexF f ((c :: cs).drop s.length)
      | none => .error s!"unexpected character '{c}'"

def lex (s : String) : Except String (List Tok) := lexF (s.length + 1) s.toList

/-- A binary operator at the head of the tokens, its precedence and the rest. -/
def binOp? : List Tok → Option (String × Nat × List Tok)
  | .sym "||" :: ts => some ("||", 1, ts)
  | .sym "&&" :: ts => some ("&&", 2, ts)
  | .sym "==" :: ts => some ("==", 3, ts)
  | .sym "===" :: ts => some ("==", 3, ts)
  | .sym "!=" :: ts => some ("!=", 3, ts)
  | .sym "!==" :: ts => some ("!=", 3, ts)
  | .sym "<" :: ts => some ("<", 4, ts)
  | .sym "<=" :: ts => some ("<=", 4, ts)
  | .sym ">" :: ts => some (">", 4, ts)
  | .sym ">=" :: ts => some (">=", 4, ts)
  | .ident "in" :: ts => some ("in", 4, ts)
  | .sym "+" :: ts => some ("+", 5, ts)
  | .sym "-" :: ts => some ("-", 5, ts)
  | .sym "*" :: ts => some ("*", 6, ts)
  | .sym "/" :: ts => some ("/", 6, ts)
  | .sym "%" :: ts => some ("%", 6, ts)
  | _ => none

mutual
/-- An expression whose operators bind at least as tightly as `mp`. -/
def pExpr : Nat → Nat → List Tok → Except String (Ast × List Tok)
  | 0, _, _ => .error "expression too deep"
  | f + 1, mp, ts => do
    let (lhs, ts) ← pUnary f ts
    pLoop f mp lhs ts
/-- Binary operators following `lhs`. -/
def pLoop : Nat → Nat → Ast → List Tok → Except String (Ast × List Tok)
  | 0, _, _, _ => .error "expression too deep"
  | f + 1, mp, lhs, ts =>
    match binOp? ts with
    | some (op, p, rest) =>
      if p ≥ mp then do
        let (rhs, ts) ← pExpr f (p + 1) rest
        pLoop f mp (.bin op lhs rhs) ts
      else .ok (lhs, ts)
    | none => .ok (lhs, ts)
/-- A prefix operator or a postfix expression. -/
def pUnary : Nat → List Tok → Except String (Ast × List Tok)
  | 0, _ => .error "expression too deep"
  | f + 1, .sym "!" :: ts => do let (e, ts) ← pUnary f ts; return (.un "!" e, ts)
  | f + 1, .sym "-" :: ts => do let (e, ts) ← pUnary f ts; return (.un "-" e, ts)
  | f + 1, ts => do
    let (e, ts) ← pPrimary f ts
    pPostfix f e ts
/-- Field access, indexing and calls after `e`. -/
def pPostfix : Nat → Ast → List Tok → Except String (Ast × List Tok)
  | 0, _, _ => .error "expression too deep"
  | f + 1, e, .sym "." :: .ident n :: ts => pPostfix f (.field e n) ts
  | f + 1, e, .sym "[" :: ts => do
    let (i, ts) ← pExpr f 0 ts
    match ts with
    | .sym "]" :: ts => pPostfix f (.index e i) ts
    | _ => .error "expected ']'"
  | f + 1, .var n, .sym "(" :: ts => do
    let (args, ts) ← pItems f ")" ts
    pPostfix f (.call n args) ts
  | _ + 1, e, ts => .ok (e, ts)
/-- A literal, a name, a parenthesised expression, a list or a record. -/
def pPrimary : Nat → List Tok → Except String (Ast × List Tok)
  | 0, _ => .error "expression too deep"
  | _ + 1, .num n :: ts => .ok (.lit (.int n), ts)
  | _ + 1, .str s :: ts => .ok (.lit (.str s), ts)
  | _ + 1, .ident "true" :: ts => .ok (.lit (.bool true), ts)
  | _ + 1, .ident "false" :: ts => .ok (.lit (.bool false), ts)
  | _ + 1, .ident "null" :: ts => .ok (.lit .null, ts)
  | _ + 1, .ident "in" :: _ => .error "unexpected 'in'"
  | _ + 1, .ident n :: ts => .ok (.var n, ts)
  | f + 1, .sym "(" :: ts => do
    let (e, ts) ← pExpr f 0 ts
    match ts with
    | .sym ")" :: ts => .ok (e, ts)
    | _ => .error "expected ')'"
  | f + 1, .sym "[" :: ts => do
    let (es, ts) ← pItems f "]" ts
    return (.list es, ts)
  | f + 1, .sym "{" :: ts => do
    let (fs, ts) ← pFields f ts
    return (.record fs, ts)
  | _ + 1, t :: _ => .error s!"unexpected {repr t}"
  | _ + 1, [] => .error "unexpected end of expression"
/-- Comma-separated expressions up to the closing symbol `close`. -/
def pItems : Nat → String → List Tok → Except String (List Ast × List Tok)
  | 0, _, _ => .error "expression too deep"
  | f + 1, close, ts =>
    match ts with
    | .sym c :: rest => if c == close then .ok ([], rest) else pItemsFrom f close ts
    | _ => pItemsFrom f close ts
/-- Comma-separated expressions, at least one, up to the closing symbol `close`. -/
def pItemsFrom : Nat → String → List Tok → Except String (List Ast × List Tok)
  | 0, _, _ => .error "expression too deep"
  | f + 1, close, ts => do
    let (e, ts) ← pExpr f 0 ts
    match ts with
    | .sym "," :: ts => do let (es, ts) ← pItemsFrom f close ts; return (e :: es, ts)
    | .sym c :: ts => if c == close then .ok ([e], ts) else .error s!"expected '{close}'"
    | _ => .error s!"expected '{close}'"
/-- Record fields `k: e` up to `}`. -/
def pFields : Nat → List Tok → Except String (List (String × Ast) × List Tok)
  | 0, _ => .error "expression too deep"
  | _ + 1, .sym "}" :: ts => .ok ([], ts)
  | f + 1, .str k :: .sym ":" :: ts => pField f k ts
  | f + 1, .ident k :: .sym ":" :: ts => pField f k ts
  | _ + 1, _ => .error "expected a record field"
/-- The value of field `k`, then the remaining fields. -/
def pField : Nat → String → List Tok → Except String (List (String × Ast) × List Tok)
  | 0, _, _ => .error "expression too deep"
  | f + 1, k, ts => do
    let (e, ts) ← pExpr f 0 ts
    match ts with
    | .sym "," :: ts => do let (fs, ts) ← pFields f ts; return ((k, e) :: fs, ts)
    | .sym "}" :: ts => .ok ([(k, e)], ts)
    | _ => .error "expected ',' or '}'"
end

/-- Parse a whole expression. -/
def parseAst (s : String) : Except String Ast := do
  let ts ← lex s
  let (e, rest) ← pExpr (16 * (ts.length + 2)) 0 ts
  match rest with
  | [] => return e
  | t :: _ => throw s!"unexpected {repr t} after the expression"

/-- One step of a location path. -/
inductive Step where
  | field (f : String)
  | index (i : Ast)
deriving Repr, Inhabited

/-- A location: a name followed by field and index steps. -/
structure Path where
  base : String
  steps : List Step
deriving Repr, Inhabited

/-- The path an expression names, if it is one. -/
def pathOf : Ast → Option Path
  | .var n => some ⟨n, []⟩
  | .field e f => (pathOf e).map fun p => { p with steps := p.steps ++ [.field f] }
  | .index e i => (pathOf e).map fun p => { p with steps := p.steps ++ [.index i] }
  | _ => none

/-- Parse a location. -/
def parsePath (s : String) : Except String Path := do
  match pathOf (← parseAst s) with
  | some p => if p.base == "in" then throw "not a location" else return p
  | none => throw s!"'{s}' is not a location"

end Harel.Native
