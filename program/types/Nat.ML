(** OUTDATED*)
(* Nat *)
(*
datatype Nat =
  Zero
| Succ  of Nat
(*----*)
(*
| NatLazy of Nat_Expre (* it may be ok, but better not *)
*)
and Nat_Expre = (*transparent*)
  (*Z*)(*Ze*) HZero
| (*S*)(*Su*) HSucc of Nat_Expre sion
(*
   "< S < S <0> > >" is printed as <S S 0> (or even  <2> ) due to transparency.
   "< S < S  n  > >" is printed as <S S n> (or even <n+2>) due to transparency.
 *)
;
type Nat_Expression                                  = Nat_Expre sion                                 ;
type Nat_Expression_Expression                       = Nat_Expression Expression                      ;
type Nat_Expression_Expression_Expression            = Nat_Expression_Expression Expression           ;
type Nat_Expression_Expression_Expression_Expression = Nat_Expression_Expression_Expression Expression;
(*...*)



val EZero                      : Nat_Expression = EInject (HZero   );
fun ESucc (en: Nat_Expression) : Nat_Expression = EInject (HSucc en);

(* Avoid this:
"
val HEZero : Nat_Expression Expre      = HQuote  EZero; (*transparent*)
val EEZero : Nat_Expression_Expression = EInject HEZero;
"
Use "EQuote" instead.
*)

(*
val EEZero                      : Nat_Expression_Expression = EInject (HEZero   );
*)

(*-----------------------------*)

(* <tests> *)

val en1       : Nat_Expression = EVar (name "n_1");

(* en1plus2' is the same as en1plus2 : *)
mute ();

val en1plus2  : Nat_Expression = ESucc (ESucc en1);  (* "<S S n_1>" *)
val en1plus2' : Nat_Expression = EInject (HSucc (EInject (HSucc (EVar (name "n_1")))));

unmute ();

val   v3     : Variable            =  name "v3";
val  ev3     : Variable_Expression =  EVar v3;
(* todo *)
val qwe      : Nat_Expression Expre      = HVar ev3;
val rty      : Nat_Expression Expre sion = EInject qwe;
val uio      : Nat_Expression            = EAnti rty;

(*
val ev3      : Nat_Expression      =  EVar ( "v");
val ev3plus1 : Nat_Expression      =  EVar (name "n_1");
*)
(*
fun name (s:string) : Variable  =
  vari (EInject (String_HQuote (string2String s)));

*)
(* </tests> *)
*)
(*-----------------------------*)

fun Nat_toInt_hlp (acc:int) ((Nat_id n):Nat) : int =
  case n of
    pZ   => acc
  | pS n => Nat_toInt_hlp (acc+1:int) (n:Nat)
;

val Nat_toInt = Nat_toInt_hlp 0;

fun Nat_dStr (pp:dStr_state) (n:Nat) : string = Int.toString (Nat_toInt n);

(*-----------------------------*)

(* there are various ways to print terms
fun Nat_Expre_dStr_hlp (en:Nat_Expre) : string =
  case n of
    HZero   => Nat_dStr Zero
  | HSucc n => Nat_Expre_dStr_hlp;

fun Nat_Expre_dStr (en:Nat_Expre) : string =

  Nat_Expre_dStr_hlp en;
*)

(*-----------------------------*)

(*
no need?
val Nat_Expression_dStr_ref            :
   (Nat_Expression            -> string           ) ref = ref blank_dStr;
*)
(****
val                       Nat_Expression_Expression_dStr_ref :
   (                      (dStr_state) -> Nat.Expression.Expression -> string) ref = ref blank_dStr;


val            Nat_Expression_Expression_Expression_dStr_ref :
   (           (dStr_state) -> Nat.Expression.Expression.Expression -> string) ref = ref blank_dStr;

val Nat_Expression_Expression_Expression_Expression_dStr_ref :
   ((dStr_state) -> Nat.Expression.Expression.Expression.Expression -> string) ref = ref blank_dStr;
****)
(*...*)


  (*(sion_dStr Nat_Expres pp en)*)
fun Nat_Expre_dStr (pp:dStr_state) ((HN hm):Nat_Expre) : string = (
  Expression_surround (pp)(* 'alqu' here is for the natural number term to look 'flat' *)
  (
  case hm of
    pZ    => (*"Ze"*)"0"
  | pS en => (*"Su"*)"S"^" "^(Nat.Expression.dStr(*_hlp*) (alqu pp:dStr_state) en)
  )
  )
;
Nat.Expre.dStr_ref := Nat_Expre_dStr;

fun
(*
  Nat_Expression_dStr_hlp (pp:dStr_state) ek = sion_dStr_hlp Nat_Expression_Expression_dStr(*_ref*)  Nat_Expre_dStr (pp:dStr_state) ek
and
*)
  Nat_Expression_dStr     (pp:dStr_state) ek = sion_dStr false TWoInPr     Nat.Expression.Expression.dStr(*_ref*)  Nat_Expre_dStr (pp:dStr_state) ek
;
Nat.Expression.dStr_ref := Nat_Expression_dStr;

(* ToDo?
fun Nat_Expre_dStr_G (pp:Nat_Expression -> string) (em:Nat_Expre) : string =
  case em of
    HZero    => (*"Ze"*)"0"
  | HSucc en => (*"Su"*)"S"^" "^(pp en)(*(Nat_Expression_dStr_hlp en)*)
;

fun Nat_Expression_dStr (en : Nat_Expression) : string =
let
  fun Nat_Expre_dStr x = Nat_Expre_dStr_G Nat_Expression_dStr x
in
  first_dStr Nat_Expression_Expression_dStr_ref Nat_Expre_dStr en
end
;
*)
(* good but a duplicate (see just above)*)
(*
fun Nat_Expression_dStr (en : Nat_Expression) : string =  first_dStr Nat_Expression_Expression_dStr_ref Nat_Expre_dStr en
*)

val Nat_Expression_Expression_dStr : (dStr_state) -> Nat.Expression.Expression -> string =
  higher_dStr Nat.Expression.Expression.Expression.dStr(*_ref*) Nat_Expression_dStr;
val _ = Nat.Expression.Expression.dStr_ref := Nat_Expression_Expression_dStr;


val Nat_Expression_Expression_Expression_dStr : (dStr_state) -> Nat.Expression.Expression.Expression -> string =
  higher_dStr Nat.Expression.Expression.Expression.Expression.dStr(*_ref*)
    Nat.Expression.Expression.dStr;
val _ = Nat.Expression.Expression.Expression.dStr_ref :=
  Nat_Expression_Expression_Expression_dStr;

(*...*)
(*
(dStr_state) ->
(pp:dStr_state)
*)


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
val enZero : Nat.Expression = EInject HZero;
(*
Def.: enZero is "0" (or <0> in my notation), a term of natural numbers.
Prop.: enZero is constant. (The word "constant" here is adjective)
I.e. it's valuation under assignment doesn't depend on assignment of values to variables.
It is so, because it has no variables.
*)
(*
"Nat.t2Expre"
*)
fun Nat_t2Expre (Nat_id n:Nat.t) : Nat.Expre = HN
  (
    case n of
      pZ   => pZ
    | pS m => pS (Nat_t2Expression m)
  )
and
  Nat_t2Expression x = EInject (Nat_t2Expre x)
;

fun Nat_EQuote n = EInject (HQuote n);

(**  For Every type afunction from an object to its expression **)

mute ();
val enm : Nat.Expression = EVar (name "abc");
(*newest*)
val en1 : Nat.Expression = EVar (name "n1");
val en1plus2 : Nat.Expression = ESucc (ESucc (en1));
val       EEZero = Nat_EQuote       EZero;
unmute ();

(*  <tests> *)
val _ = meta_test "print (Nat.Expression.dStr dStr_init en1plus2)";
val _ = meta_test "print (Nat.Expression.dStr dStr_init EZero)";
val _ = meta_test "print (Nat.Expression.Expression.dStr dStr_init EEZero)";

mute (); (* PolyML.print_depth 1; *)
val      REEZero =     EAnti        EEZero;
val     EREEZero = Nat_EQuote      REEZero;
val    REREEZero =     EAnti      EREEZero;
val   EREREEZero = Nat_EQuote    REREEZero;
val  REREREEZero =     EAnti    EREREEZero;
val EREREREEZero = Nat_EQuote  REREREEZero;
unmute (); (* PolyML.print_depth default_depth; *)


(*
About "type Nat_Expression = Nat_Expre sion;"
Note: (* quote marks use is enforced here for the readability *)
Use only the type named "Nat_Expression" for natural number expressionns.
Do _not_ use the type named "Nat expression" for that.
The polytype expression expects a parameter which is an expression.
For any type "'aExpr" the type "'a_Expre  expression".
The polytype named "Expression" contains not all expressions:
it contains only expressions of expressions.
Moreover, Expr
*)

val _ = meta_test "print (Nat.Expression.dStr dStr_init enZero)";
val _ = meta_test "print (Nat.Expression.dStr dStr_init enm)";
val _ = meta_test "print (Nat.Expression.dStr dStr_init en1plus2)";

(*
val _ = meta_test "print (Nat.Expression.dStr dStr_init uio)";
*)

(* <tests> *)



