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

(*-----------------------------*)
(*-----------------------------*)

signature VoidSig =
sig
  eqtype t
end;
 
structure Void :> VoidSig =
struct
  type t = unit;
end;

type Void = Void.t;

(*-----------------------------*)
(*-----------------------------*)


datatype Variable =
  namelvl     of string * nat * (nat option) (* actual variable *)
;

type Variable_Expre = unit; (* todo later *)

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
and (** An auxillary subtype; the type of the primitive expressions of expressions: **)
  'a_Expression Expre = (* this polytype must be a transformation of Expr polytype *)
 (* Q: All of its arguments must be expressions? A: Yes. *)
 (* Q: Can it see EInject?                       A: Yes. *)
  HVar    of                 Variable_Expre sion
| HInject of            'a_Expression (*Expre sion*) (*transparent?*)
| HLazy   of 'a_Expression Expre sion Expre sion
;

type       'a Expression =       'a Expre sion; (* two steps to make a type of expressions *)
type Variable_Expression = Variable_Expre sion; (* special case (repeat for every basic type)*)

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

fun name s = namelvl (s,Nat.zero,NONE); 
val vx = name "x";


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
(*-----------------------------*)

(* Unit *)
datatype Unit =
  Asterisk
;
datatype Unit_Expre = 
  HAsterisk
;
(*
type Unit_Expre = Unit;  
*)

(*
reminder:
type       'a Expression =       'a Expre sion; 
*)


type Unit_Expression                       = Unit_Expre sion                      ;
type Unit_Expression_Expression            = Unit_Expression Expression           ;
type Unit_Expression_Expression_Expression = Unit_Expression_Expression Expression;
type Unit_Expression_Expression_Expression_Expression = Unit_Expression_Expression_Expression Expression;
(*...*)
(*
Note: 
The type 'Unit Expression' is not used and forbidden.
Use only the type 'Unit_Expression'.
*)


(*
no need?
val Unit_Expression_upp_ref            :
   (Unit_Expression            -> string           ) ref = ref blank;
*)

val Unit_Expression_Expression_upp_ref : 
   (Unit_Expression_Expression -> string           ) ref = ref blank;

val Unit_Expression_Expression_Expression_upp_ref :
   (Unit_Expression_Expression_Expression -> string) ref = ref blank;

val Unit_Expression_Expression_Expression_Expression_upp_ref :
   (Unit_Expression_Expression_Expression_Expression -> string) ref = ref blank;

val Unit_Expression_Expression_Expression_Expression_upp_ref :
   (Unit_Expression_Expression_Expression_Expression -> string) ref = ref blank;

(*...*)


fun Unit_upp (u:Unit) : string =
  case u of
    Asterisk => "*" (* Alternatives are: either "*" or "()". *)
;

fun Unit_Expre_upp (uh:Unit_Expre) : string =
  case uh of
    HAsterisk => "Asterisk"
;
  

(*  <tests> *)
(* (a_EE_upp_ref : ('a_Expre sion Expre sion -> string) ref ) *)
(first_upp : ('a_Expre sion Expre sion -> string) ref -> 
('a_Expre -> string) -> 'a_Expre sion -> string
);
(higher_upp : ('a_Expression Expre sion Expre sion -> string) ref ->
('a_Expression -> string) -> 'a_Expression Expre sion -> string);
(* </tests> *)

val Unit_Expression_upp : Unit_Expression -> string =
first_upp Unit_Expression_Expression_upp_ref Unit_Expre_upp;


val Unit_Expression_Expression_upp : Unit_Expression_Expression -> string =
  higher_upp Unit_Expression_Expression_Expression_upp_ref Unit_Expression_upp;

val _ = Unit_Expression_Expression_upp_ref := Unit_Expression_Expression_upp;

val Unit_Expression_Expression_Expression_upp : Unit_Expression_Expression_Expression -> string =
  higher_upp Unit_Expression_Expression_Expression_Expression_upp_ref Unit_Expression_Expression_upp;

val _ = Unit_Expression_Expression_Expression_upp_ref := Unit_Expression_Expression_Expression_upp;

(*
val _ = Unit_Expression_Expression_Expression_Expression_upp_ref := Unit_Expression_Expression_Expression_Expression_upp;
*)
(* etc... *)
(*-----------------------------*)
(*-----------------------------*)

(* Bool *)
datatype Bool =
  False
| True
;

datatype Bool_Expre = (*transparent*)
  HFalse
| HTrue
;

(*type BoolExpr = (Bool, Bool_Expre) Expr;*)
type Bool_Expression                       = Bool_Expre sion                      ;
type Bool_Expression_Expression            = Bool_Expression Expression           ;
type Bool_Expression_Expression_Expression = Bool_Expression_Expression Expression;
(*...*)

(*-----------------------------*)
(*-----------------------------*)

(* Nat *)
(* BAAAADD
datatype 'a functorNat =
  fZero
| fSucc  of 'a functorNat
| INJ of 'a
;

datatype fixpointNat =
  q of fixpointNat functorNat 
;

val fZero':fixpointNat = q (fZero      );
val fOne  :fixpointNat = q (fSucc (INJ fZero));
val fTwo  :fixpointNat = q (fSucc (INJ fOne ));

qqqq;
*)
(*

datatype 'a functorNat =
  fZero
| fSucc  of ('a functorNat) sion
;


 BAD
 *)

datatype Nat =
  Zero
| Succ  of Nat
(*----*)
(*
| NatLazy of Nat_Expre (* it may be ok, but better not *)
*)
and Nat_Expre = (*transparent*)
  (*Ze*) HZero
| (*Su*) HSucc of Nat_Expre sion
(*
   "< S < S <0> > >" is printed as <S S 0> (or even  <2> ) due to transparency.
   "< S < S  n  > >" is printed as <S S n> (or even <n+2>) due to transparency.
 *)
;
type Nat_Expression                       = Nat_Expre sion                      ;
type Nat_Expression_Expression            = Nat_Expression Expression           ;
type Nat_Expression_Expression_Expression = Nat_Expression_Expression Expression;
type Nat_Expression_Expression_Expression_Expression = Nat_Expression_Expression_Expression Expression;
(*...*)


val EZero                      : Nat_Expression = EInject (HZero   );
fun ESucc (en: Nat_Expression) : Nat_Expression = EInject (HSucc en);

val HEZero : Nat_Expression Expre      = HInject  EZero; (*transparent*)
val EEZero : Nat_Expression_Expression = EInject HEZero;

(*
val EEZero                      : Nat_Expression_Expression = EInject (HEZero   );
*)

(*-----------------------------*)

(* <tests> *)

val en1       : Nat_Expression = EVar (name "n_1");

(* en1plus2' is the same as en1plus2 : *)
val en1plus2  : Nat_Expression = ESucc (ESucc en1);  (* "<S S n_1>" *)
val en1plus2' : Nat_Expression = EInject (HSucc (EInject (HSucc (EVar (name "n_1")))));

(* </tests> *)

(*-----------------------------*)
fun Nat_toInt_hlp (acc:int) (n:Nat) : int =
  case n of
    Zero   => acc
  | Succ n => Nat_toInt_hlp (acc+1:int) (n:Nat)
;

val Nat_toInt = Nat_toInt_hlp 0;

fun Nat_upp (n:Nat) : string = Int.toString(Nat_toInt n);

(*-----------------------------*)

(* there are various ways to print terms
fun Nat_Expre_upp_hlp (en:Nat_Expre) : string =
  case n of
    HZero   => Nat_upp Zero
  | HSucc n => Nat_Expre_upp_hlp;

fun Nat_Expre_upp (en:Nat_Expre) : string =
  
  Nat_Expre_upp_hlp en;
*)

(*-----------------------------*)

(*
no need?
val Nat_Expression_upp_ref            :
   (Nat_Expression            -> string           ) ref = ref blank;
*)

val Nat_Expression_Expression_upp_ref : 
   (Nat_Expression_Expression -> string           ) ref = ref blank;

val Nat_Expression_Expression_Expression_upp_ref :
   (Nat_Expression_Expression_Expression -> string) ref = ref blank;

val Nat_Expression_Expression_Expression_Expression_upp_ref :
   (Nat_Expression_Expression_Expression_Expression -> string) ref = ref blank;

(*...*)


fun Nat_Expre_upp (*(pp:Nat_Expression -> string)*) (em:Nat_Expre) : string =
  case em of
    HZero    => (*"Ze"*)"0"
  | HSucc en => (*"Su"*)"S"^" "^(Nat_Expression_upp_hlp en)(*(sion_upp Nat_Expres pp en)*)
and 
  Nat_Expression_upp_hlp ek = sion_upp_hlp Nat_Expression_Expression_upp_ref  Nat_Expre_upp ek
and 
  Nat_Expression_upp     ek = sion_upp     Nat_Expression_Expression_upp_ref  Nat_Expre_upp ek
;
(* good but a duplicate (see just above)
val Nat_Expression_upp : Nat_Expression -> string =
  first_upp Nat_Expre_upp;
*)

val Nat_Expression_Expression_upp : Nat_Expression_Expression -> string =
  higher_upp Nat_Expression_Expression_Expression_upp_ref Nat_Expression_upp;
  
val _ = Nat_Expression_Expression_upp_ref := Nat_Expression_Expression_upp;

val Nat_Expression_Expression_Expression_upp : Nat_Expression_Expression_Expression -> string =
  higher_upp Nat_Expression_Expression_Expression_Expression_upp_ref Nat_Expression_Expression_upp;

val _ = Nat_Expression_Expression_Expression_upp_ref := Nat_Expression_Expression_Expression_upp;

(*...*)
(*  <tests> *)

val REEZero = ELazy EEZero;


val _ = meta_test "print (Nat_Expression_upp en1plus2)";
val _ = meta_test "print (Nat_Expression_upp EZero)";
val _ = meta_test "print (Nat_Expression_Expression_upp EEZero)";
val _ = meta_test "print (Nat_Expression_upp REEZero)";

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
datatype Alphabet =
  lA
| lB
| lC
(*...*)
| lZ
;
(* It seems like there no need in 
"
datatype Alphabet_Expre = (*transparent*)
  HlA
| HlB
| HlC
(*...*)
| HlZ
;
"
or
"
datatype Alphabet_Expre =
  AB_H  of Alphabet
;
"
and
"type Alphabet_Expression = Alphabet_Expre sion;"

(because it would be too detailed)
Expressions start with Char.
*)

fun Alphabet_upper_upp (letter:Alphabet) : string =
(
  case letter of
  lA => "A"
| lB => "B"
| lC => "C"
(*...*)
| lZ => "Z"
)
;
fun Alphabet_lower_upp (letter:Alphabet) : string =
(
  case letter of
  lA => "a"
| lB => "b"
| lC => "c"
(*...*)
| lZ => "z"
)
;

(* there are various ways to print terms
fun Nat_Expre_upp_hlp (en:Nat_Expre) : string =
  case n of
    HZero   => Nat_upp Zero
  | HSucc n => Nat_Expre_upp_hlp;

fun Nat_Expre_upp (en:Nat_Expre) : string =
  
  Nat_Expre_upp_hlp en;
*)


(* DEL
fun Nat_Expre_upp (*(pp:Nat_Expression -> string)*) (em:Nat_Expre) : string =
  case em of
    HZero    => "Ze"
  | HSucc en => "Su"^" "^(Nat_Expression_upp en)(*(sion_upp Nat_Expres pp en)*)
and 
    Nat_Expression_upp ek = sion_upp Nat_Expre_upp ek
;
*)

(*
xxx_upp just converts content to a fancy string, while
xxx_qupp also putrs inside appropriately chosen delimiters:
" " for strings,
' ' for chars,
< > for terms,
[| |] for antiquotations,
etc
*)

(*-----------------------------*)
(*-----------------------------*)

datatype Digit            =  D0 |  D1 |  D2 |  D3 |  D4 |  D5 |  D6 |  D7 |  D8 |  D9;

fun Digit_upp d = 
  case d of
    D0 => "0"
  | D1 => "1"
  | D2 => "2"
  | D3 => "3"
  | D4 => "4"
  | D5 => "5"
  | D6 => "6"
  | D7 => "7"
  | D8 => "8"
  | D9 => "9"
;

(*
Too detailed:

datatype Digit_Expre      = HD0 | HD1 | HD2 | HD3 | HD4 | HD5 | HD6 | HD7 | HD8 | HD9;

or

datatype Digit_Expre =
  Digit_H  of Digit
;

type     Digit_Expression = Digit_Expre sion;
*)

(*-----------------------------*)
(*-----------------------------*)

datatype Char =
  Lower     of Alphabet
| Upper     of Alphabet
| Digit     of Digit
(*
| SpecSymb  of SpecialSymbol 
*)
;

fun Char_upp c = 
  case c of
    Lower  (a:Alphabet) => Alphabet_lower_upp a
  | Upper  (a:Alphabet) => Alphabet_upper_upp a
  | Digit  (d:Digit   ) =>          Digit_upp d
;
(*
Too detailed:
datatype Char_Expre = (*transparent*)
  HLower     of Alphabet_Expression
| HUpper     of Alphabet_Expression
| HDigit     of    Digit_Expression
;
*)

type Char_Expre = Char;
fun Char_Expre_upp c = Char_upp c;


type Char_Expression = Char_Expre sion;

(*-----------------------------*)
(*-----------------------------*)

datatype String = 
  Empty
| PushBack of String * Char
;

datatype String_Expre = (*transparent*)
  HEmpty
| HPushBack of ((String_Expre sion) * Char_Expression)
(*
and
  String_Expression' = (* transparent *)
  String_Expression of String_Expre sion 
*)
;

type String_Expression = String_Expre sion;

(*-----------------------------*)
(*-----------------------------*)

fun main_DEMO() = ();

fun main() = (
  (*use_color();*)
  (*main_DEMO ();*)
  
  ()
);

