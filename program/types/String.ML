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

