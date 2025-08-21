(** rlwrap poly --use half.ML **)
PolyML.use "libs/000_use_all_libs.ML";

PolyML.Compiler.reportUnreferencedIds := true;
PolyML.Compiler.reportDiscardFunction := true;
PolyML.Compiler.reportDiscardNonUnit  := true;

val eClassSubst  = "Variables in the class are bounded by a quantifier.";
val ePropTermNotFound  = "Formula not found in ctx.";
val eBadSimSubst = "Bad simultaneous substitution.";

val show_tests  = false;
PolyML.print_depth 1000;
fun print_endl s = print (s^"\n");


(*-----------------------------*)
(*-----------------------------*)


datatype Variable =
  namelvl     of string * nat * (nat option) (* actual variable *)
;
type Variable_Expre = unit; (* todo later *)

fun name s = namelvl (s,Nat.zero,NONE); 
val vx = name "x";

(*

This definition is different from others in the following sense:
constructors "Inject" are used trasparently: it is pretended that the type has all constructors
from the type which is being injected.
It is done in this way, because otherwise with each additional suffix "-Expression" the amount
of constructors would have grown parabolically: k, k+2, k+5, k+8, ... , k + (3m - 1), ... .

The idea is to pretend that code of this program is written a bit differently, without
actually writing lots of duplicating code for every possible amount of the suffix "-Expression".

There is no type xxxExpre in the theory of the proof assistant, it exists only in implementation.
Such invisible types and functions are called "transparent".
There are only simulated types in the theory: xxxExpression, xxxExpressionExpression, ... .

*)

datatype 'a_Expre sion = (** Type that adds variables and delayed computations. **)
(*Variable: (EVar "х") represents (x:'a Expression)*)
  EVar    of Variable (* Variables for expressions! (not for 'a). *)
(*Generated*)
| EInject of 'a_Expre (* It injects all constants of the type 'a_Expre. *) (*transparent*)
(*Lazy and the rest*)
| ELazy   of 'a_Expre sion Expre sion
(* previous implementation*)
and (** An auxillary subtype; the type of the primitive expressions of expressions: **)
  'a_Expression Expre = (* this polytype must be a transformation of Expr polytype *)
 (* Q: All of its arguments must be expressions? A: Yes. *)
 (* Q: Can it see EInject?                       A: Yes. *)
  HVar    of                 Variable_Expre sion
| HInject of            'a_Expression (*Expre sion*) (*transparent?*)
| HLazy   of 'a_Expression Expre sion Expre sion
(*
and (** An auxillary subtype; the type of the primitive expressions of expressions: **)
  'a_Expre sionExpre = (* this polytype must be a transformation of Expr polytype *)
 (* Q: All of its arguments must be expressions? A: Yes. *)
 (* Q: Can it see EInject?                       A: Yes. *)
  HVar    of                 Variable_Expre sion
| HInject of            'a_Expre sion (*Expre sion*) (*transparent?*)
| HLazy   of 'a_Expression Expre sionExpre sion
;
*)
;

type       'a Expression =       'a Expre sion; (* two steps to make a type of expressions *)
type Variable_Expression = Variable_Expre sion; (* special case (repeat for every basic type)*)


(*
TODO: 
WHAT: forbid the use of function HInject and type Expre.
 HOW: via Opaque signature
 WHY: the type 'a_Expression must be an expression for real.
*)
fun EQuote (x:'a_Expre sion) : 'a_Expre sion Expression = EInject (HInject x); (*suspicious! -_-*)


(* Tests: synonyms of types' names *)
val _ =
  let
    val    EVar_test1 :                  Variable  ->  'a sion        = EVar   ;
    val   ELazy_test1 : ('a_Expre sion Expression) -> ('a_Expre sion) = ELazy  ;
    val   ELazy_test2 : ('a Expre sion Expression) -> ('a Expre sion) = ELazy  ;
    val   ELazy_test3 : ('a Expression Expression) -> ('a Expression) = ELazy  ;
    val EInject_test1 :                  'a_Expre  ->  'a_Expre sion  = EInject;
    val EInject_test2 :                  'a Expre  ->  'a Expression  = EInject;
  in
    ()
  end;




fun Variable_upp ((namelvl (v,_,_)):Variable) : string = v;
fun Variable_Expre_upp (_:Variable Expre) : string = "todo later";
fun Variable_Expression_upp (_:Variable_Expression) : string = "todo later";
(**
When xxxExpre is defined manually, thenn xxxExpression must also be defined manually.
**)

val _ = print_endl ("----");
val _ = print_endl (Variable_upp vx);
val _ = print_endl ("----");
(*
type 'string_Expre LazyType = ('string_Expre, ('string_Expre Expre)) sion;
*)
(*
fun sion_upp' (a_upp:'q -> string) (ah_upp:'qExpre -> string) (ae:('qExpre) sion) : string = "Estop"
and Expre_upp' (a_upp:'q -> string) (ah:'qExpre) : string = "Hstop";

fun sion_upp'' (a_upp:'q -> string) (ah_upp:'qExpre -> string) (ae:('qExpre) sion) : string = "Estop"
and Expre_upp'' (a_upp:'q -> string) (ah:'qExpre) : string = "Hstop";

*)

fun sion_upp_hlp'' (a_Expre_upp  :  'a_Expre -> string) (ae:'a_Expre sion):string="Estop"
and Expression_Expre_upp''(ae_upp:'a_Expression -> string)(ah:'a_Expression Expre) : string = "Hstop";


fun faux 
(*funcs*)
(*
(sion_upp_hlp'' : ('a_Expre -> string) ->('a_Expre sion)->string)
(Expression_Expre_upp'' : ('a_Expression -> string)->('a_Expression Expre)-> string)
*)
(* sic!
(sion_upp_hlp'' : ('a_Expre -> string) ->('a_Expre sion)->string)
(Expression_Expre_upp'' : ('a_Expression -> string)->('a_Expression Expre)-> string)
*)
(*args*)
(a_Expre_upp  :  'a_Expre -> string) (ae:'a_Expre sion) = (
    let
      fun a_Expression_upp (**) b = sion_upp_hlp'' a_Expre_upp b
      fun a_Expression_Expre_upp q = Expression_Expre_upp'' a_Expression_upp q
    in  
    (*sion_upp a_Expre_upp (Expre_upp a_Expre_upp) y*)
    ""
    end
)
;


(*
type 'Expre sionVariable = Variable;

sion_upp_hlp Nat_Expression_Expression_upp_ref  Nat_Expre_upp
*)
fun sion_upp_hlp (*a_upp:'a -> string*) (a_EE_upp_ref : ('a_Expre sion Expre sion -> string) ref )
(a_Expre_upp  :  'a_Expre -> string) (ae:'a_Expre sion) : string =
(* print <...> not here! *)
  case (ae:'a_Expre sion) of
    EVar    (v:Variable) => (Variable_upp v)(*^":(_)sion"*)
  | EInject (c:'a_Expre) => (a_Expre_upp c)(* print <...> not here! *)
  | ELazy   (y:'a_Expre sion Expre sion) => ("[|"^(
    let
(*
      fun a_Expression_upp (**) b = sion_upp_hlp a_Expre_upp b;
      fun a_Expression_Expre_upp q = Expression_Expre_upp a_Expression_upp q;
*)
    in  
    (*sion_upp a_Expre_upp (Expre_upp a_Expre_upp) y*)
    (*"(not implemented)"*)
    (
      !a_EE_upp_ref y
    )
    end    
  )^
  (*sion_upp' a_Expre_upp (Expre_upp' ah_upp) y*)
  ""^"|]")
and Expression_Expre_upp (*...*) (ae_upp:'a_Expression -> string) (aeh:'a_Expression Expre) : string = (*transparent*)
(* ("<"^( *)
  case aeh of 
    HVar    (ev:Variable_Expression) => Variable_Expression_upp ev (*sion_upp'' Variable_upp Variable_Expre_upp ev*)
  | HInject (ec:'a_Expression (*Expression*)) =>
      (
      let
        (*fun q x = sion_upp (Expression_Expre_upp ae_upp) x*)
        fun f x = x
      in  
        (*""*)
        ae_upp ec
      (*  
        (sion_upp'' ae_upp(*remove*) (Expression_Expre_upp ae_upp) ec)   (*TODO*)
      *)
      end
      )
  | HLazy   (ey:'a_Expression Expression Expression) => 
let
  fun ah_upp (ah:'a_Expression Expre) : string = Expression_Expre_upp ae_upp aeh
  (*
  fun ae_upp (ae:'a_Expre sion) = (sion_upp'' a_upp ah_upp) ae
  *)
in
  ""(*sion_upp'' ae_upp (Expre_upp'' aeh_upp)  ey*)
end
(* )^">") *)
and sion_upp g a b = ("<"^(sion_upp_hlp g a b)^">")
(*
and (*?*)
  Expression_Expre_qupp a1 = (fn s => ("<"^(s)^">")) o (Expression_Expre_upp a1)
*)
;
(* There is no need in the following?:
fun Expression_Expression_upp ? ? ? = ... ;
*)


val blank : 'a -> string = (fn _ => "(not yet implemented)");

(* (a_EE_upp_ref : ('a_Expre sion Expre sion -> string) ref ) *)
fun  first_upp g a_Expre_upp ea = sion_upp_hlp g           a_Expre_upp ea ;
fun higher_upp g             ex = sion_upp_hlp g (Expression_Expre_upp ex);


(*-----------------------------*)
PolyML.use "types/Void.ML";
PolyML.use "types/Unit.ML";
PolyML.use "types/Bool.ML";
PolyML.use "types/Nat.ML";
PolyML.use "types/Char.ML";
PolyML.use "types/String.ML";
(*-----------------------------*)

(*  <tests> *)


val       EEZero = EQuote       EZero;

val _ = meta_test "print (Nat_Expression_upp en1plus2)";
val _ = meta_test "print (Nat_Expression_upp EZero)";
val _ = meta_test "print (Nat_Expression_Expression_upp EEZero)";


val      REEZero = ELazy       EEZero;
val     EREEZero = EQuote     REEZero;
val    REREEZero = ELazy     EREEZero;
val   EREREEZero = EQuote   REREEZero;
val  REREREEZero = ELazy   EREREEZero;
val EREREREEZero = EQuote REREREEZero;




val    EEAsterisk = EQuote    EAsterisk;
val   REEAsterisk = ELazy    EEAsterisk;
val  EREEAsterisk = EQuote  REEAsterisk;
val REREEAsterisk = ELazy  EREEAsterisk;


val _ = meta_test "print (Nat_Expression_upp REEZero)";
val _ = meta_test "print (Nat_Expression_upp REREREEZero)";
val _ = meta_test "print (Nat_Expression_Expression_upp EREREREEZero)";

val _ = meta_test "print (Unit_Expression_upp EAsterisk)";
val _ = meta_test "print (Unit_Expression_Expression_upp EEAsterisk)";
val _ = meta_test "print (Unit_Expression_upp REREEAsterisk)";
(* </tests> *)

(*
About "type Nat_Expression = Nat_Expre sion;"
Note: (* quote marks use is enforced here for the readability *)
Use only the type named "Nat_Expression" for natural number expressionns.
Do _not_ use the type named "Nat Expression" for that.
The polytype Expression expects a parameter which is an expression. 
For any type "'aExpr" the type "'a_Expre  Expression".
The polytype named "Expression" contains not all expressions:
it contains only expressions of expressions.
Moreover. Expr
*)

datatype Expressions = (* for demostration purposes *)
(* first order expressions *)
  Bool_Expression of Bool_Expression
|  Nat_Expression of  Nat_Expression
(*...*)
(* higher order expressions *)
| Expression of Expressions Expression
;
 
(* Examples: *)
val nZero : Nat = Zero;
(*
Def.: nZero is zero, a natural number. *)
(**
A variable is not a number.
There are variables of type Nat, but they are not natural numbers themselves.
%There are
%For any type 
**)
val enZero : Nat_Expression = EInject HZero;
(*
Def.: enZero is "0" (or <0> in my notation), a term of natural numbers.
Prop.: enZero is constant. (The word "constant" here is adjective)
I.e. it's valuation under assignment doesn't depend on assignment of values to variables.
It is so, because it has no variables.
*)
val enm : Nat_Expression = EVar (name "m");


val _ = meta_test "print (Nat_Expression_upp enZero)";
val _ = meta_test "print (Nat_Expression_upp enm)";
val _ = meta_test "print (Nat_Expression_upp en1plus2)";


(*
Def.: enm is "m", also a term of natural numbers.
Prop.: enm is variable. (The word "variable" here is adjective.)
*)

(*
 Zero is a number
HZero is a symbol of a number
EZero is a term of a number
*)

(*-----------------------------*)

(*-----------------------------*)

fun main_DEMO() = ();

fun main() = (
  (*use_color();*)
  (*main_DEMO ();*)
  
  ()
);

