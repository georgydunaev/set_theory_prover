(*-----------------------------*)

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
   (pp_state -> Unit_Expression_Expression -> string           ) ref = ref blank;

val Unit_Expression_Expression_Expression_upp_ref :
   (pp_state -> Unit_Expression_Expression_Expression -> string) ref = ref blank;

val Unit_Expression_Expression_Expression_Expression_upp_ref :
   (pp_state -> Unit_Expression_Expression_Expression_Expression -> string) ref = ref blank;

val Unit_Expression_Expression_Expression_Expression_upp_ref :
   (pp_state -> Unit_Expression_Expression_Expression_Expression -> string) ref = ref blank;

(*...*)
(* Asterisk = <*> *)

fun Unit_upp (pp:pp_state) (u:Unit) : string =
  case u of
    Asterisk => "*" (* Alternatives are: either "*" or "()". *)
;

fun Unit_Expre_upp (pp:pp_state) (uh:Unit_Expre) : string =
  case uh of
    HAsterisk => Expression_surround pp sStar (*"Asterisk"*)
;
  
(***
(*  <tests> *)
(* (a_EE_upp_ref : ('a_Expre sion Expre sion -> string) ref ) *)
(first_upp : ((pp_state) -> 'a_Expre sion Expre sion -> string) ref -> 
((pp_state)->'a_Expre -> string) -> 'a_Expre sion -> string
);
(higher_upp : ('a_Expression Expre sion Expre sion -> string) ref ->
('a_Expression -> string) -> 'a_Expression Expre sion -> string);
(* </tests> *)
***)

val Unit_Expression_upp : (pp_state) -> Unit_Expression -> string =
  first_upp Unit_Expression_Expression_upp_ref Unit_Expre_upp;


val Unit_Expression_Expression_upp : (pp_state) -> Unit_Expression_Expression -> string =
  higher_upp Unit_Expression_Expression_Expression_upp_ref Unit_Expression_upp;

val _ = Unit_Expression_Expression_upp_ref := Unit_Expression_Expression_upp;

val Unit_Expression_Expression_Expression_upp : (pp_state) -> Unit_Expression_Expression_Expression -> string =
  higher_upp Unit_Expression_Expression_Expression_Expression_upp_ref Unit_Expression_Expression_upp;

val _ = Unit_Expression_Expression_Expression_upp_ref := Unit_Expression_Expression_Expression_upp;

(*
val _ = Unit_Expression_Expression_Expression_Expression_upp_ref := Unit_Expression_Expression_Expression_Expression_upp;
*)
(* etc... *)
(*-----------------------------*)

