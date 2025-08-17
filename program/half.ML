(** rlwrap poly --use newchecker.ML **)
PolyML.use "fun";
PolyML.use "errorhandling";
PolyML.use "unicodedefs";
PolyML.use "nat";
PolyML.use "main";
PolyML.use "devhelpers";


PolyML.Compiler.reportUnreferencedIds := true;
PolyML.Compiler.reportDiscardFunction := true;
PolyML.Compiler.reportDiscardNonUnit  := true;

val eClassSubst  = "Variables in the class are bounded by a quantifier.";
val ePropTermNotFound  = "Formula not found in ctx.";
val eBadSimSubst = "Bad simultaneous substitution.";

val show_tests = false;
PolyML.print_depth 1000;
fun print_endl s = print (s^"\n");

type nat = Nat.t;

signature VOID =
sig
  eqtype t
end;
 
structure Void :> VOID =
struct
  type t = unit;
end;
type Void = Void.t;


datatype Variable =
  namelvl     of string * nat * (nat option) (* actual variable *)
;

type VariableExpre = unit; (* todo later *)

datatype 'aExpre Ssion = (** Type that adds variables and delayed computations. **)
(*Variable: (EVar "х") represents (x:'a Expression)*)
  EVar    of Variable (* a variable for expressions! (not for 'a). *)
(*Generated*)
| EInject of 'aExpre  (* injects all constants of the type 'aExpre *)
(*Lazy and the rest*)
| ELazy   of  (('aExpre Ssion) Expre) Ssion
and (** An auxillary subtype; the type of the primitive expressions of expressions: **)
  'aExpreSsion Expre = (* this polytype must be a transformation of Expr polytype *)
 (* all of its arguments must be expressions? yes *)
 (* can it see EInject? yes *)
  HVar    of (VariableExpre) Ssion  
| HInject of (('aExpreSsion Expre) Ssion)  (*exceptional? transparent? wrong? *)
| HLazy   of (((('aExpreSsion Expre) Ssion) Expre) Ssion)
;

type 'a Expression = ('a Expre) Ssion; (* two steps to make a type of expressions *)
type VariableExpression = VariableExpre Ssion; (* special case (repeat for every basic type)*)

(* tests: *)
val _ =
  let
    val    EVar_test1 : Variable -> 'a Ssion = EVar;
    val   ELazy_test1 : (('a_Expre Ssion) Expression) -> ('a_Expre Ssion) = ELazy;
    val   ELazy_test2 : (('a Expre Ssion) Expression) -> ('a Expre Ssion) = ELazy;
    val   ELazy_test3 : (('a Expression ) Expression) -> ('a Expression ) = ELazy;
    val EInject_test1 : 'a_Expre -> 'a_Expre Ssion = EInject;
    val EInject_test2 : 'a Expre -> 'a Expression  = EInject;
  in
    ()
  end;
(* Symmetric:(really bad)
  'bSsion Expre = (* this polytype must be a transformation of Expr polytype *)
  HVar    of (VariableExpre) Ssion
| HInject of ('bSsion)
| HLazy   of ((('bSsion Expre) Ssion) Expre) Ssion
;
*)
(*bad
  HVar    of (VariableExpre) Ssion
| HInject of ('q Expre) Ssion
| HLazy   of ((('q Expre) Ssion) Expre) Ssion
*)
(**saved:
and (** An auxillary subtype; the type of the primitive expressions of expressions: **)
  'aExpre_Ssion Expre = (* this polytype must be a transformation of Expr polytype *)
  HVar    of (VariableExpre) Ssion
| HInject of (('aExpre_Ssion Expre) Ssion)
| HLazy   of ((('aExpre_Ssion Expre) Ssion) Expre) Ssion
*)
(**)
val vx = namelvl ("x",Nat.zero,NONE);


fun Variable_upp ((namelvl (v,_,_)):Variable) : string = v;
fun VariableExpre_upp (_:Variable Expre) : string = "todo later";
fun VariableExpression_upp (_:VariableExpression) : string = "todo later";
(**
When xxxExpre is defined manually, thenn xxxExpression must also be defined manually.
**)

val _ = print_endl ("----");
val _ = print_endl (Variable_upp vx);
val _ = print_endl ("----");
(*
type 'stringExpre LazyType = ('stringExpre, ('stringExpre Expre)) Ssion;
*)
fun Ssion_upp' (a_upp:'q -> string) (ah_upp:'qExpre -> string) (ae:('qExpre) Ssion) : string = "Estop"
and Expre_upp' (a_upp:'q -> string) (ah:'qExpre) : string = "Hstop";

fun Ssion_upp'' (a_upp:'q -> string) (ah_upp:'qExpre -> string) (ae:('qExpre) Ssion) : string = "Estop"
and Expre_upp'' (a_upp:'q -> string) (ah:'qExpre) : string = "Hstop";

(*
type 'Expre SsionVariable = Variable;
*)
fun Ssion_upp (a_upp:'a -> string) (aExpre_upp  :  'aExpre -> string) (ae:('aExpre) Ssion) : string =
(* print <...> not here! *)
  case (ae:'aExpre Ssion) of
    EVar    (v:Variable) => (Variable_upp v)(*^":(_)Ssion"*)
  | EInject (c:'aExpre)  => (*"<"^*)(aExpre_upp c)(*^">"*)
  | ELazy   (y:('aExpre Ssion) Expre Ssion) => ("[|"^(
    (*Ssion_upp aExpre_upp (Expre_upp aExpre_upp) y*)""
  )^
  (*Ssion_upp' aExpre_upp (Expre_upp' ah_upp) y*)
  ""^"|]")
and ExpressionExpre_upp (ae_upp:'aExpression -> string) (aeh:'aExpression Expre) : string =
("<"^(
  case aeh of 
    HVar    (ev:VariableExpression) => VariableExpression_upp ev (*Ssion_upp'' Variable_upp VariableExpre_upp ev*)
  | HInject (ec:('aExpression) Expression) =>
      (Ssion_upp'' ae_upp (ExpressionExpre_upp ae_upp) ec)   (*TODO*)
  | HLazy   (ey:(('aExpression) Expression) Expression) => 
let
  fun ah_upp (ah:'aExpression Expre) = (ExpressionExpre_upp ae_upp) aeh
  (*
  fun ae_upp (ae:'aExpre Ssion) = (Ssion_upp'' a_upp ah_upp) ae
  *)
in
  ""(*Ssion_upp'' ae_upp (Expre_upp'' aeh_upp)  ey*)
end
)^">")
(*and Expression_upp  = ...*)
;
(*
fun Expression_upp ('a Expression) = Ex 
*)
(**)
(* BOOL *)
datatype Bool =
  False
| True;
datatype BoolExpre = 
  HFalse
| HTrue
;
(*type BoolExpr = (Bool, BoolExpre) Expr;*)
type BoolExpression = (BoolExpre) Ssion;

(* Nat *)
datatype Nat =
  Zero
| Succ of Nat;

datatype NatExpre = 
  HZero 
| HSucc of NatExpression' (*(Nat,NatExpre) Expr*)
and
 NatExpression' =
  NatExpression of (NatExpre) Ssion  (*hack due to imposibility of simultaneous def
  with "type NatExpr = (Nat, NatExpre) Expr" in SML. The only constructor of
   the sml type NatExpr, with the same name "NatExpr", is "transparent": 
  it is not a part of the theory, it is just a technical part of the implementation.*)
;

val EZero = EInject HZero;

type NatExpression = (NatExpre) Ssion;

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
datatype AlphabetExpre =
  HlA
| HlB
| HlC
(*...*)
| HlZ
;
type AlphabetExpression = AlphabetExpre Ssion;

datatype Char =
  lowercase of Alphabet
| uppercase of Alphabet
| number    of Nat
;
datatype CharExpre =
  Hlowercase of AlphabetExpression
| Huppercase of AlphabetExpression
| Hnumber    of NatExpression
;
type CharExpression = CharExpre Ssion;

datatype String = 
  Empty
| PushBack of String * Char
;
datatype StringExpre = 
  HEmpty
| HPushBack of (StringExpression' * CharExpression)
and
 StringExpression' = (* transparent *)
  StringExpression of StringExpre Ssion 
;

type StringExpression = StringExpre Ssion;
(**)
fun main_DEMO() = ();

fun main() = (
  (*use_color();*)
  (*main_DEMO ();*)
  
  ()
);

