(** OUTDATED
(* Nat *)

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

(*-----------------------------*)
fun Nat_toInt_hlp (acc:int) (n:Nat) : int =
  case n of
    Zero   => acc
  | Succ n => Nat_toInt_hlp (acc+1:int) (n:Nat)
;

val Nat_toInt = Nat_toInt_hlp 0;

fun Nat_upp (pp:pp_state) (n:Nat) : string = Int.toString (Nat_toInt n);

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

val                       Nat_Expression_Expression_upp_ref :
   (                      (pp_state) -> Nat_Expression_Expression -> string) ref = ref blank;

val            Nat_Expression_Expression_Expression_upp_ref :
   (           (pp_state) -> Nat_Expression_Expression_Expression -> string) ref = ref blank;

val Nat_Expression_Expression_Expression_Expression_upp_ref :
   ((pp_state) -> Nat_Expression_Expression_Expression_Expression -> string) ref = ref blank;

(*...*)


  (*(sion_upp Nat_Expres pp en)*)
fun Nat_Expre_upp (pp:pp_state) (em:Nat_Expre) : string = (
  Expression_surround (pp)(* 'alqu' here is for the natural number term to look 'flat' *)
  (
  case em of
    HZero    => (*"Ze"*)"0"
  | HSucc en => (*"Su"*)"S"^" "^(Nat_Expression_upp(*_hlp*) (alqu pp:pp_state) en)
  )
  )
and
(*
  Nat_Expression_upp_hlp (pp:pp_state) ek = sion_upp_hlp Nat_Expression_Expression_upp_ref  Nat_Expre_upp (pp:pp_state) ek
and
*)
  Nat_Expression_upp     (pp:pp_state) ek = sion_upp     Nat_Expression_Expression_upp_ref  Nat_Expre_upp (pp:pp_state) ek
;

(* ToDo?
fun Nat_Expre_upp_G (pp:Nat_Expression -> string) (em:Nat_Expre) : string =
  case em of
    HZero    => (*"Ze"*)"0"
  | HSucc en => (*"Su"*)"S"^" "^(pp en)(*(Nat_Expression_upp_hlp en)*)
;

fun Nat_Expression_upp (en : Nat_Expression) : string =
let
  fun Nat_Expre_upp x = Nat_Expre_upp_G Nat_Expression_upp x
in
  first_upp Nat_Expression_Expression_upp_ref Nat_Expre_upp en
end
;
*)
(* good but a duplicate (see just above)*)
(*
fun Nat_Expression_upp (en : Nat_Expression) : string =  first_upp Nat_Expression_Expression_upp_ref Nat_Expre_upp en
*)

val Nat_Expression_Expression_upp : (pp_state) -> Nat_Expression_Expression -> string =
  higher_upp Nat_Expression_Expression_Expression_upp_ref Nat_Expression_upp;
val _ = Nat_Expression_Expression_upp_ref := Nat_Expression_Expression_upp;


val Nat_Expression_Expression_Expression_upp : (pp_state) -> Nat_Expression_Expression_Expression -> string =
  higher_upp Nat_Expression_Expression_Expression_Expression_upp_ref Nat_Expression_Expression_upp;
val _ = Nat_Expression_Expression_Expression_upp_ref := Nat_Expression_Expression_Expression_upp;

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


**)



