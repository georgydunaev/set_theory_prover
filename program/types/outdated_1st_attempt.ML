(***********************************
datatype ('string,'stringHalf) Expr =
(*Variable*)
  ExprVar   of Variable
(*Generated*)
| ExprConst of 'string   (*Const*)
(*Lazy and the rest*)
| ExprLazy  of ('stringHalf, ('stringHalf Half)) Expr (* == 'stringHalf LazyType  *)
and
  'q Half = (* this polytype must be a transformation of Expr polytype *)
  HExprVar   of (Variable, Variable Half) Expr
| HExprConst of ('q, 'q Half) Expr
| HExprLazy  of (('q, 'q Half) Expr, (('q, 'q Half) Expr) Half) Expr
;
type 'stringHalf LazyType = ('stringHalf, ('stringHalf Half)) Expr;


fun Variable_upp ((namelvl (v,_,_)):Variable) : string = v;
fun VariableHalf_upp (_:Variable Half) : string = "todo later";


fun Expr_upp' (a_upp:'q -> string) (ah_upp:'q Half -> string) (ae:('q,'q Half) Expr) : string = "Estop"
and Half_upp' (a_upp:'q -> string) (ah:'q Half) : string = "Hstop";

fun Expr_upp'' (a_upp:'q -> string) (ah_upp:'q Half -> string) (ae:('q,'q Half) Expr) : string = "Estop"
and Half_upp'' (a_upp:'q -> string) (ah:'q Half) : string = "Hstop";


fun Expr_upp (a_upp:'q1 -> string) (ah_upp:'q1 Half -> string) (ae:('q1,'q1 Half) Expr) : string =
  case ae of
    ExprVar   v => "todo v"
  | ExprConst c => "<"^(a_upp c)^">"
  | ExprLazy  y => "[|"^(Expr_upp' ah_upp (Half_upp' ah_upp) y)^"|]"
and Half_upp (a_upp:'a -> string) (ah:'a Half) : string =
  case ah of 
    HExprVar   ev => Expr_upp'' Variable_upp VariableHalf_upp ev
  | HExprConst ec => Expr_upp'' a_upp (Half_upp' a_upp) ec
  | HExprLazy  ey => 
let
  fun ah_upp (ah:'a Half) = (Half_upp'' a_upp) ah
  fun ae_upp (ae: = (Expr_upp'' a_upp ah_upp) ae
in
  Expr_upp'' ae_upp (Half_upp'' ah_upp)  ey
end
;
  
(* BOOL *)
datatype Bool =
  False
| True;
datatype BoolHalf = 
  HFalse
| HTrue
;
type BoolExpr = (Bool, BoolHalf) Expr;

(* Nat *)
datatype Nat =
  Zero
| Succ of Nat;

datatype NatHalf = 
  HZero 
| HSucc of NatExpr' (*(Nat,NatHalf) Expr*)
and
 NatExpr' =
  NatExpr of (Nat, NatHalf) Expr  (*hack due to imposibility of simultaneous def
  with "type NatExpr = (Nat, NatHalf) Expr" in SML. The only constructor of
   the sml type NatExpr, with the same name "NatExpr", is "transparent": 
  it is not a part of the theory, it is just a technical part of the implementation.*)
;

val EZero = ExprConst HZero;

type NatExpr = (Nat, NatHalf) Expr;

(*
 Zero is a number
HZero is a symbol of a number
EZero is a term of a number
*)

(**)
datatype Alphabet =
  lA
| lB
| lC
(*...*)
| lZ
;
datatype AlphabetHalf =
  HlA
| HlB
| HlC
(*...*)
| HlZ
;
type AlphabetExpr = (Alphabet, AlphabetHalf) Expr;

datatype Char =
  lowercase of Alphabet
| uppercase of Alphabet
| number    of Nat
;
datatype CharHalf =
  lowercase of AlphabetExpr
| uppercase of AlphabetExpr
| number    of NatExpr
;
type CharExpr = (Char, CharHalf) Expr;

datatype String = 
  Empty
| PushBack of String * Char
;
datatype StringHalf = 
  HEmpty
| HPushBack of (StringExpr' * Char)
and
 StringExpr' = (* transparent *)
  StringExpr of (String, StringHalf) Expr 
;

type StringExpr = (String, StringHalf) Expr;

(*
type Expr = (, Half) Expr;
*)
(**????!!!!
datatype 'q Half =
  HExprVar   of (Variable, Variable Half) Expr
| HExprConst of ('q, 'q Half) Expr
| HExprLazy  of (('q, 'q Half) Expr, (('q, 'q Half) Expr) Half) Expr
and 
('string,'stringHalf) Expr =
(*Variable*)
  ExprVar   of Variable
(*Generated*)
| ExprConst of 'stringHalf   (*Const*)
(*Lazy and the rest*)
| ExprLazy  of ('stringHalf, ('stringHalf Half)) Expr (*LazyComputation*)
;
*)

qwerty;

(*
datatype 'string Expr =
(*Variable*)
  ExprVar   of Variable
(*Generated*)
| ExprConst of 'string   (*Const*)
(*Lazy and the rest*)
| ExprLazy  of 'string ExprExpr (*LazyComputation*)

and
'a ExprExpr =
(*Variable*)
  EExprVar   of Variable
(*Generated*)
| EExprExprVar   of (Variable Expr)
| EExprExprConst of ('a Expr)
| EExprExprLazy  of ('a ExprExpr) Expr (*LazyComputation*)
(*Lazy and the rest*)
| EExpr of 'a ExprExprExpr
;
(*
it doesn't stabilise, it grows
Maybe it is possible to contain it? (separate type with only 3 generated constructors)
*)
and 'q Half =
  HExprVar   of (Variable) Expr
| HExprConst of ('q) Expr
| HExprLazy  of ('q ExprExpr) Expr
and 'a ExprExpr =
(*Variable*)
  EExprVar   of Variable
(*Generated*)
| EExprConst of (('a Half) Expr)
(*Lazy and the rest*)
| EExpr      of 'a ExprExprExpr
;
type Stmt = Theory' * Ctx * Fm;
type StmtHalf = (Theory' Expr)*(Ctx Expr)*(Fm Expr);
type StmtExprConst = StmtHalf;

datatype ('string,'stringHalf) Expr =
(*Variable*)
  ExprVar   of Variable
(*Generated*)
| ExprConst of 'string   (*Const*)
(*Lazy and the rest*)
| ExprLazy  of ('stringHalf, ('stringHalf Half)) Expr (*LazyComputation*)
;

type StmtExpr = 


*)


(*
datatype stringTerm =
  StringVar       of Variable
| StringQuote     of string
| StringAntiquote of stringTermTerm
;
*)
(*
datatype VariableTerm =
  namelvl     of string Term * nat Term* (nat option) (* actual variable *)
| VariableVar of Variable                             (* variable of a variable *)
| VariableAntiquote of Variable Term                   (*not yet possible *)
;
*)

***********************************)

