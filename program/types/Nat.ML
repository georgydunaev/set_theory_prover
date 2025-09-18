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
val HEZero : Nat_Expression Expre      = HInject  EZero; (*transparent*)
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
val uio      : Nat_Expression            = ELazy rty;

(*
val ev3      : Nat_Expression      =  EVar ( "v");
val ev3plus1 : Nat_Expression      =  EVar (name "n_1");
*)
(*
fun name (s:string) : Variable  =
  vari (EInject (String_HInject (string2String s)));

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

fun Nat_dstr (pp:pp_state) (n:Nat) : string = Int.toString (Nat_toInt n);

(*-----------------------------*)

(* there are various ways to print terms
fun Nat_Expre_dstr_hlp (en:Nat_Expre) : string =
  case n of
    HZero   => Nat_dstr Zero
  | HSucc n => Nat_Expre_dstr_hlp;

fun Nat_Expre_dstr (en:Nat_Expre) : string =

  Nat_Expre_dstr_hlp en;
*)

(*-----------------------------*)

(*
no need?
val Nat_Expression_dstr_ref            :
   (Nat_Expression            -> string           ) ref = ref blank_dstr;
*)
(****
val                       Nat_Expression_Expression_dstr_ref :
   (                      (pp_state) -> Nat.Expression.Expression -> string) ref = ref blank_dstr;


val            Nat_Expression_Expression_Expression_dstr_ref :
   (           (pp_state) -> Nat.Expression.Expression.Expression -> string) ref = ref blank_dstr;

val Nat_Expression_Expression_Expression_Expression_dstr_ref :
   ((pp_state) -> Nat.Expression.Expression.Expression.Expression -> string) ref = ref blank_dstr;
****)
(*...*)


  (*(sion_dstr Nat_Expres pp en)*)
fun Nat_Expre_dstr (pp:pp_state) ((HN hm):Nat_Expre) : string = (
  Expression_surround (pp)(* 'alqu' here is for the natural number term to look 'flat' *)
  (
  case hm of
    pZ    => (*"Ze"*)"0"
  | pS en => (*"Su"*)"S"^" "^(Nat.Expression.dstr(*_hlp*) (alqu pp:pp_state) en)
  )
  )
;
Nat.Expre.dstr_ref := Nat_Expre_dstr;

fun 
(*
  Nat_Expression_dstr_hlp (pp:pp_state) ek = sion_dstr_hlp Nat_Expression_Expression_dstr_ref  Nat_Expre_dstr (pp:pp_state) ek
and
*)
  Nat_Expression_dstr     (pp:pp_state) ek = sion_dstr     Nat.Expression.Expression.dstr_ref  Nat_Expre_dstr (pp:pp_state) ek
;
Nat.Expression.dstr_ref := Nat_Expression_dstr;

(* ToDo?
fun Nat_Expre_dstr_G (pp:Nat_Expression -> string) (em:Nat_Expre) : string =
  case em of
    HZero    => (*"Ze"*)"0"
  | HSucc en => (*"Su"*)"S"^" "^(pp en)(*(Nat_Expression_dstr_hlp en)*)
;

fun Nat_Expression_dstr (en : Nat_Expression) : string =
let
  fun Nat_Expre_dstr x = Nat_Expre_dstr_G Nat_Expression_dstr x
in
  first_dstr Nat_Expression_Expression_dstr_ref Nat_Expre_dstr en
end
;
*)
(* good but a duplicate (see just above)*)
(*
fun Nat_Expression_dstr (en : Nat_Expression) : string =  first_dstr Nat_Expression_Expression_dstr_ref Nat_Expre_dstr en
*)

val Nat_Expression_Expression_dstr : (pp_state) -> Nat.Expression.Expression -> string =
  higher_dstr Nat.Expression.Expression.Expression.dstr_ref Nat_Expression_dstr;
val _ = Nat.Expression.Expression.dstr_ref := Nat_Expression_Expression_dstr;


val Nat_Expression_Expression_Expression_dstr : (pp_state) -> Nat.Expression.Expression.Expression -> string =
  higher_dstr Nat.Expression.Expression.Expression.Expression.dstr_ref
    Nat.Expression.Expression.dstr;
val _ = Nat.Expression.Expression.Expression.dstr_ref :=
  Nat_Expression_Expression_Expression_dstr;

(*...*)
(*
(pp_state) ->
(pp:pp_state)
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
mute ();
val enm : Nat.Expression = EVar (name "abc");
(*newest*)
val en1 : Nat.Expression = EVar (name "n1");
val en1plus2 : Nat.Expression = ESucc (ESucc (en1));
val       EEZero = EQuote       EZero;
unmute ();

(*  <tests> *)
val _ = meta_test "print (Nat.Expression.dstr pp_init en1plus2)";
val _ = meta_test "print (Nat.Expression.dstr pp_init EZero)";
val _ = meta_test "print (Nat.Expression.Expression.dstr pp_init EEZero)";

PolyML.print_depth 1;
val      REEZero = ELazy       EEZero;
val     EREEZero = EQuote     REEZero;
val    REREEZero = ELazy     EREEZero;
val   EREREEZero = EQuote   REREEZero;
val  REREREEZero = ELazy   EREREEZero;
val EREREREEZero = EQuote REREREEZero;
PolyML.print_depth default_depth;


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

val _ = meta_test "print (Nat.Expression.dstr pp_init enZero)";
val _ = meta_test "print (Nat.Expression.dstr pp_init enm)";
val _ = meta_test "print (Nat.Expression.dstr pp_init en1plus2)";

(*
val _ = meta_test "print (Nat.Expression.dstr pp_init uio)";
*)

(* <tests> *)



