(*-----------------------------*)
(* OUTDATED:
(* Unit *)
datatype Unit =
  Asterisk
;
datatype Unit_Expre =
  HAsterisk
;
val EAsterisk = EInject HAsterisk;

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
*)
(*
Note:
The type 'Unit Expression' is not used and forbidden.
Use only the type 'Unit_Expression'.
*)


fun Unit_EQuote n = EInject (HQuote n);

val Unit_Expression_Expression_dStr_ref :
   (dStr_state -> Unit.Expression.Expression -> string           ) ref =
    ref (blank_dStr "Unit_Expression_Expression");
fun Unit_Expression_Expression_dStr     x y =
   !Unit_Expression_Expression_dStr_ref x y;

val Unit_Expression_Expression_Expression_dStr_ref :
   (dStr_state -> Unit.Expression.Expression.Expression -> string) ref =
    ref (blank_dStr "Unit_Expression_Expression_Expression");
fun Unit_Expression_Expression_Expression_dStr     x y =
   !Unit_Expression_Expression_Expression_dStr_ref x y;

val Unit_Expression_Expression_Expression_Expression_dStr_ref :
   (dStr_state -> Unit.Expression.Expression.Expression.Expression -> string) ref =
    ref (blank_dStr "Unit_Expression_Expression_Expression_Expression");
fun Unit_Expression_Expression_Expression_Expression_dStr x y =
   !Unit_Expression_Expression_Expression_Expression_dStr_ref x y;


(* Asterisk = <*> *)

fun Unit_dStr (pp:dStr_state) (u:Unit) : string =
  case u of
    Asterisk => "*" (* Alternatives are: either "*" or "()". *)
;

fun Unit_Expre_dStr (pp:dStr_state) (uh:Unit.Expre) : string =
  case uh of
    (numeral Asterisk) => Expression_surround pp sStar (*"Asterisk"*)
;


val Unit_Expression_dStr : (dStr_state) -> Unit.Expression -> string =
  first_dStr Unit_Expression_Expression_dStr Unit_Expre_dStr;


val Unit_Expression_Expression_dStr : (dStr_state) -> Unit.Expression.Expression -> string =
  higher_dStr Unit.Expression.Expression.Expression.dStr Unit_Expression_dStr;

val _ = Unit.Expression.Expression.dStr_ref := Unit_Expression_Expression_dStr;

val Unit_Expression_Expression_Expression_dStr : (dStr_state) -> Unit.Expression.Expression.Expression -> string =
  higher_dStr Unit_Expression_Expression_Expression_Expression_dStr Unit_Expression_Expression_dStr;

val _ = Unit.Expression.Expression.Expression.dStr_ref := Unit_Expression_Expression_Expression_dStr;

(*
val _ =
  Unit.Expression.Expression.Expression.Expression.dStr_ref
  :=
  Unit_Expression_Expression_Expression_Expression_dStr;
*)

(*-----------------------------*)


(* <tests> *)

val     EAsterisk = NumQuote     Asterisk;
val    EEAsterisk = Unit_EQuote    EAsterisk;
val   EEEAsterisk = Unit_EQuote   EEAsterisk;
val  EEEEAsterisk = Unit_EQuote  EEEAsterisk;


val    EEAsterisk = Unit_EQuote    EAsterisk;
val   REEAsterisk = EAnti    EEAsterisk;
val  EREEAsterisk = Unit_EQuote  REEAsterisk;
val REREEAsterisk = EAnti  EREEAsterisk;


val _ = meta_test "print (Nat.Expression.dStr dStr_init REEZero)";
val _ = meta_test "print (Nat.Expression.dStr dStr_init REREREEZero)";
val _ = meta_test "print (Nat.Expression.Expression.dStr dStr_init EREREREEZero)";

val _ = meta_test "print (Unit.Expression.dStr dStr_init EAsterisk)";
val _ = meta_test "print (Unit.Expression.Expression.dStr dStr_init EEAsterisk)";
val _ = meta_test "print (Unit.Expression.dStr dStr_init REREEAsterisk)";

(* </tests> *)


