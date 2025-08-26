(*-----------------------------*)
(* KEEP IT PRIMITIVE ! *)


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
(*!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!
VERY GOOD, but do it later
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
*)

(* for the faster development, but also it may stay this way: *)
type Char = char;
fun char2Char (x:char) : Char = x;
fun Char2char (x:Char) : char = x;

(* A constructor is called trivial, when it has no parameters. *)
type Char_Expre = Char; (* It is possible, since Char has no non-trivial constructors.*)
(*but it's better to do it via datatype *)
fun Char_HInject    (x:Char) : Char_Expre  = x; (*BAD NAMING!*)
fun Char2Char_Expre (x:Char) : Char_Expre  = x;
fun Char_Expre2Char (x:Char_Expre) : Char  = x; (* since Char is just an Enumeration, it is possible *)

(*
This makes sound:
print_endl ("qqq"^(str (Char.chr 7))^"www");

print_endl (str #"\^D");

https://en.wikipedia.org/wiki/ASCII#Character_set

let val s = ("a"^(str (Char.chr 0))) in print_endl ("|"^s^"|"); (String.size s) end;
|a|
val it = 2: int
let val s = ("a") in print_endl ("|"^s^"|"); (String.size s) end;
|a|
val it = 1: int

*)
(*-----------------------------*)

(*
datatype 'a List =
  INil
| ICons of Char * 'a List
*)
val i1 = [] : 'a list;
val i2 = (::) : 'a * 'a list -> 'a list;

(*
the following is too deep: (and may not be possible)

datatype Char_list_Expre =
  SNil
| SCons of Char_Expression * Char_Expre sion list_Expre sion
;

Simplified:(not yet)

datatype Char_list_Expre =
  SNil
| SCons of Char_Expression * Char_Expre sion list_Expre sion
;

*)
(* GOOD!
datatype 'Char list_Expre =
  SNil
| SCons of ('Char_Expre sion) * ('Char_Expre sion) list_Expre sion
;
*)
(*
datatype 'Char list_Expre =
  SNil
| SCons of ('Char_Expre sion) * (('Char_Expre sion) list_Expre sion)
;
*)


(**
WOW
datatype 'Char_Expre erpxE_list_Expre =
  HNil
| HCons of ('Char_Expre sion) * ((('Char_Expre sion) Expre) erpxE_list_Expre sion)
;
**)

(********* SUPER, MOVING IT TO HALF.ML

datatype 'Char_Expre erpxE_list_Expre =
  HNil
| HCons of ('Char_Expre sion) * ('Char_Expre erpxE_list_Expre sion)
;

type String = Char_Expression;
type String_Expression = String Expression;

type Variable = String Expression; (*it may be extended, but better not*)

(*
datatype 'a listExpre =
  HNil
| HCons of CharExpression * 'a listExpre sion
;
*)

***********)









