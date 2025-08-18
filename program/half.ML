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

datatype 'a_Expre sion = (** Type that adds variables and delayed computations. **)
(*Variable: (EVar "х") represents (x:'a Expression)*)
  EVar    of Variable (* Variables for expressions! (not for 'a). *)
(*Generated*)
| EInject of 'a_Expre (* It injects all constants of the type 'a_Expre. *)
(*Lazy and the rest*)
| ELazy   of 'a_Expre sion Expre sion
and (** An auxillary subtype; the type of the primitive expressions of expressions: **)
  'a_Expression Expre = (* this polytype must be a transformation of Expr polytype *)
 (* Q: All of its arguments must be expressions? A: Yes. *)
 (* Q: Can it see EInject?                       A: Yes. *)
  HVar    of                 Variable_Expre sion
| HInject of            'a_Expression (*Expre sion*)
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

fun sion_upp'' (a_upp:'q -> string)(ah_upp:'qExpre -> string)(ae:'qExpre sion):string="Estop"
and Expre_upp''(a_upp:'q -> string)(ah:'qExpre) : string = "Hstop";




(*
type 'Expre sionVariable = Variable;
*)
fun sion_upp (*a_upp:'a -> string*) (a_Expre_upp  :  'a_Expre -> string) (ae:'a_Expre sion) : string =
(* print <...> not here! *)
  case (ae:'a_Expre sion) of
    EVar    (v:Variable) => (Variable_upp v)(*^":(_)sion"*)
  | EInject (c:'a_Expre)  => (*"<"^*)(a_Expre_upp c)(*^">"*)
  | ELazy   (y:'a_Expre sion Expre sion) => ("[|"^(
    (*sion_upp a_Expre_upp (Expre_upp a_Expre_upp) y*)""
  )^
  (*sion_upp' a_Expre_upp (Expre_upp' ah_upp) y*)
  ""^"|]")
and Expression_Expre_upp (*...*) (ae_upp:'a_Expression -> string) (aeh:'a_Expression Expre) : string =
("<"^(
  case aeh of 
    HVar    (ev:Variable_Expression) => Variable_Expression_upp ev (*sion_upp'' Variable_upp Variable_Expre_upp ev*)
  | HInject (ec:'a_Expression (*Expression*)) =>
      (
      let
        (*fun q x = sion_upp (Expression_Expre_upp ae_upp) x*)
        fun f x = x
      in  
        ""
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
)^">")
;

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
reminder:
type       'a Expression =       'a Expre sion; 
*)
type Unit_Expression                       = Unit_Expre sion                      ;
type Unit_Expression_Expression            = Unit_Expression Expression           ;
type Unit_Expression_Expression_Expression = Unit_Expression_Expression Expression;
(*...*)
(*
Note: 
The type 'Unit Expression' is not used and forbidden.
Use only the type 'Unit_Expression'.
*)

fun Unit_upp (u:Unit) : string =
  case u of
    Asterisk => "*" (* Alternatives are: either "*" or "()". *)
;

fun Unit_Expre_upp (uh:Unit_Expre) : string =
  case uh of
    HAsterisk => "Asterisk"
;
  
fun  first_upp a_Expre_upp ea = sion_upp           a_Expre_upp ea ;
fun higher_upp             ex = sion_upp (Expression_Expre_upp ex);

val Unit_Expression_upp : Unit_Expression -> string = first_upp Unit_Expre_upp;

val Unit_Expression_Expression_upp : Unit_Expression_Expression -> string =
  higher_upp Unit_Expression_upp;

val Unit_Expression_Expression_Expression_upp : Unit_Expression_Expression_Expression -> string =
  higher_upp Unit_Expression_Expression_upp;

(* etc... *)
(*-----------------------------*)
(*-----------------------------*)

(* Bool *)
datatype Bool =
  False
| True
;

datatype Bool_Expre = 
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
datatype Nat =
  Zero
| Succ  of Nat
(*----*)
(*
| NatLazy of Nat_Expre (* it may be ok, but better not *)
*)
and Nat_Expre = 
  (*Ze*) HZero 
| (*Su*) HSucc of Nat_Expre sion
;
type Nat_Expression                       = Nat_Expre sion;
type Nat_Expression_Expression            = Nat_Expression Expression;
type Nat_Expression_Expression_Expression = Nat_Expression_Expression Expression;
(*...*)


val EZero                      : Nat_Expression = EInject (HZero   );
fun ESucc (en: Nat_Expression) : Nat_Expression = EInject (HSucc en);

val HEZero : Nat_Expression Expre      = HInject  EZero;
val EEZero : Nat_Expression_Expression = EInject HEZero;

(*
val EEZero                      : Nat_Expression_Expression = EInject (HEZero   );
*)

(*-----------------------------*)

(* <tests> *)

val en1       : Nat_Expression = EVar (name "n_1");
val en1plus2  : Nat_Expression = ESucc (ESucc en1);  (* "<SSn>" *)
val en1plus2' : Nat_Expression = EInject (HSucc (EInject (HSucc (EVar (name "n_1")))));
(* en1plus2' is the same as en1plus2 *)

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

fun Nat_Expre_upp (*(pp:Nat_Expression -> string)*) (em:Nat_Expre) : string =
  case em of
    HZero    => "Ze"
  | HSucc en => "Su"^" "^(Nat_Expression_upp en)(*(sion_upp Nat_Expres pp en)*)
and 
  Nat_Expression_upp ek = sion_upp Nat_Expre_upp ek
;
(* good but a duplicate
val Nat_Expression_upp : Nat_Expression -> string = first_upp Nat_Expre_upp;
*)
val Nat_Expression_Expression_upp : Nat_Expression_Expression -> string =
  higher_upp Nat_Expression_upp;

val Nat_Expression_Expression_Expression_upp : Nat_Expression_Expression_Expression -> string =
  higher_upp Nat_Expression_Expression_upp;


(*test*)
fun testfun (s:string) (e:unit->'a) : 'a = 
let
val _ = print_endl "======";
val _ = print_endl " TEST ";
val _ = print_endl "======";
val _ = print " INPUT"
val _ = print_endl ((*"'"^*)" "^"\""^s^"\""^" "(*^"'"*));
val _ = print ("OUTPUT"^" "^"\"");
val ou = e (); 
val _ = print_endl ("\"");
val _ = print_endl "======";
in
 ou
end;

(* <tests> *)




fun meta_test (s:string) : unit =  (
  let
     val text : string  = "\
\ val _ = (\
\   testfun (         \""^s^"\" )\
\           (fn () => ("^s^") )\
\ );";

        val outstreamfilename = "tmpTEST.ML";

	val out_stream = TextIO.openOut(outstreamfilename);
	val _ = TextIO.output(out_stream, "(** This file is automatically generated **)\n");

        (*
        val tmpl = (List.map (fn s => (entry "SetTerms" "SE" s)) smalltypes);
        val tmps = (String.concatWith "\n" tmpl);
        *)

        val _ = TextIO.output(out_stream, text(*tmps*));

        (*
	val _ = TextIO.setOutstream(TextIO.stdOut, sast); (** recovering the stream **)	
	*)
        val _ = TextIO.closeOut(out_stream);
  in
    use "tmpTEST.ML";
    ()
  end
)


val _ = meta_test "print (Nat_Expression_upp en1plus2)";
val _ = meta_test "print (Nat_Expression_upp EZero)";
val _ = meta_test "print (Nat_Expression_Expression_upp EEZero)";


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
datatype Alphabet_Expre =
  HlA
| HlB
| HlC
(*...*)
| HlZ
;
type Alphabet_Expression = Alphabet_Expre sion;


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

fun Nat_Expre_upp (*(pp:Nat_Expression -> string)*) (em:Nat_Expre) : string =
  case em of
    HZero    => "Ze"
  | HSucc en => "Su"^" "^(Nat_Expression_upp en)(*(sion_upp Nat_Expres pp en)*)
and 
    Nat_Expression_upp ek = sion_upp Nat_Expre_upp ek
;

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
datatype Digit_Expre      = HD0 | HD1 | HD2 | HD3 | HD4 | HD5 | HD6 | HD7 | HD8 | HD9;
type     Digit_Expression = Digit_Expre sion;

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
datatype Char_Expre =
  HLower     of Alphabet_Expression
| HUpper     of Alphabet_Expression
| HDigit     of    Digit_Expression
;
type Char_Expression = Char_Expre sion;

(*-----------------------------*)
(*-----------------------------*)

datatype String = 
  Empty
| PushBack of String * Char
;
datatype String_Expre = 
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

