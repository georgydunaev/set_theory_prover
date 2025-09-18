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


(*
no need?
val Unit_Expression_dstr_ref            :
   (Unit_Expression            -> string           ) ref = ref blank_dstr;
*)

val Unit_Expression_Expression_dstr_ref :
   (pp_state -> Unit.Expression.Expression -> string           ) ref = ref blank_dstr;

val Unit_Expression_Expression_Expression_dstr_ref :
   (pp_state -> Unit.Expression.Expression.Expression -> string) ref = ref blank_dstr;

val Unit_Expression_Expression_Expression_Expression_dstr_ref :
   (pp_state -> Unit.Expression.Expression.Expression.Expression -> string) ref = ref blank_dstr;

val Unit_Expression_Expression_Expression_Expression_dstr_ref :
   (pp_state -> Unit.Expression.Expression.Expression.Expression -> string) ref = ref blank_dstr;

(*...*)
(* Asterisk = <*> *)

fun Unit_dstr (pp:pp_state) (u:Unit) : string =
  case u of
    Asterisk => "*" (* Alternatives are: either "*" or "()". *)
;

fun Unit_Expre_dstr (pp:pp_state) (uh:Unit.Expre) : string =
  case uh of
    (numeral Asterisk) => Expression_surround pp sStar (*"Asterisk"*)
;

(***
(*  <tests> *)
(* (a_EE_dstr_ref : ('a_Expre sion Expre sion -> string) ref ) *)
(first_dstr : ((pp_state) -> 'a_Expre sion Expre sion -> string) ref ->
((pp_state)->'a_Expre -> string) -> 'a_Expre sion -> string
);
(higher_dstr : ('a_Expression Expre sion Expre sion -> string) ref ->
('a_Expression -> string) -> 'a_Expression Expre sion -> string);
(* </tests> *)
***)

val Unit_Expression_dstr : (pp_state) -> Unit.Expression -> string =
  first_dstr Unit_Expression_Expression_dstr_ref Unit_Expre_dstr;


val Unit_Expression_Expression_dstr : (pp_state) -> Unit.Expression.Expression -> string =
  higher_dstr Unit.Expression.Expression.Expression.dstr_ref Unit_Expression_dstr;

val _ = Unit.Expression.Expression.dstr_ref := Unit_Expression_Expression_dstr;

val Unit_Expression_Expression_Expression_dstr : (pp_state) -> Unit.Expression.Expression.Expression -> string =
  higher_dstr Unit_Expression_Expression_Expression_Expression_dstr_ref Unit_Expression_Expression_dstr;

val _ = Unit.Expression.Expression.Expression.dstr_ref := Unit_Expression_Expression_Expression_dstr;

(*
val _ =
  Unit.Expression.Expression.Expression.Expression.dstr_ref
  :=
  Unit_Expression_Expression_Expression_Expression_dstr;
*)
(* etc... *)
(*-----------------------------*)



(* <tests> *)

val     EAsterisk = NumQuote     Asterisk;
val    EEAsterisk =   EQuote    EAsterisk;
val   EEEAsterisk =   EQuote   EEAsterisk;
val  EEEEAsterisk =   EQuote  EEEAsterisk;
(*
val as0:Value =                    VUnit ( Asterisk)  ;
val as1:Value = VInject (EInject (HVUnit (EAsterisk)));
*)



val    EEAsterisk = EQuote    EAsterisk;
val   REEAsterisk = ELazy    EEAsterisk;
val  EREEAsterisk = EQuote  REEAsterisk;
val REREEAsterisk = ELazy  EREEAsterisk;



val _ = meta_test "print (Nat.Expression.dstr pp_init REEZero)";
val _ = meta_test "print (Nat.Expression.dstr pp_init REREREEZero)";
val _ = meta_test "print (Nat.Expression.Expression.dstr pp_init EREREREEZero)";

val _ = meta_test "print (Unit.Expression.dstr pp_init EAsterisk)";
val _ = meta_test "print (Unit.Expression.Expression.dstr pp_init EEAsterisk)";
val _ = meta_test "print (Unit.Expression.dstr pp_init REREEAsterisk)";

(* </tests> *)



