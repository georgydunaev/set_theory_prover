(*** Not used currently
(*-----------------------------*)
(* KEEP IT PRIMITIVE ! *)

structure Alphabet =
struct
  datatype Alphabet_t =
    lA
  | lB
  | lC
  (*...*)
  | lZ
  ;
(*
  local
    type Alphabet_t = t
  in
*)  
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

  fun upper_dstr (letter:Alphabet_t) : string =
  (
    case letter of
      lA => "A"
    | lB => "B"
    | lC => "C"
    (*...*)
    | lZ => "Z"
  );
  fun lower_dstr (letter:Alphabet_t) : string =
  (
    case letter of
      lA => "a"
    | lB => "b"
    | lC => "c"
    (*...*)
    | lZ => "z"
  );
  (*
  end
  *)
  type t = Alphabet_t;
end;


(* there are various ways to print terms
fun Nat_Expre_dstr_hlp (en:Nat_Expre) : string =
  case n of
    HZero   => Nat_dstr Zero
  | HSucc n => Nat_Expre_dstr_hlp;

fun Nat_Expre_dstr (en:Nat_Expre) : string =

  Nat_Expre_dstr_hlp en;
*)


(*
xxx_dstr just converts content to a fancy string, while
xxx_qdstr also putrs inside appropriately chosen delimiters:
" " for strings,
' ' for chars,
< > for terms,
[| |] for antiquotations,
etc
*)

(*-----------------------------*)
(*-----------------------------*)

structure Y_Digit =
struct
  structure Digit =
  struct
    datatype Digit_t = D0 | D1 | D2 | D3 | D4 | D5 | D6 | D7 | D8 | D9;
(*
    local
      type Digit_t = t
    in
*)
      fun Digit_dstr d = (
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
      );
(*
    end
*)
    type t = Digit_t;
  end;
end;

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

fun Char_dstr c =
  case c of
    Lower  (a:Alphabet) => Alphabet_lower_dstr a
  | Upper  (a:Alphabet) => Alphabet_upper_dstr a
  | Digit  (d:Digit   ) =>          Digit_dstr d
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

(*
structure PreChar =
struct
*)
signature CHAR =
sig
  include CHAR;
  eqtype t;
  eqtype expre;
end


structure Char : CHAR =
struct
  open Char;
  type t = char;
  type expre = t;
end

(***** OR:

structure MyChar =
struct
  type t = char;
  type expre = t;
  local
    type Char = t
    type Char_Expre = expre
  in
    fun of_char (x: char) :  Char = x;
    fun to_char (x: Char) :  char = x;

    (* A constructor is called trivial, when it has no parameters. *)
     (* It is possible, since Char has no non-trivial constructors.*)
    (*but it's better to do it via datatype *)
    fun HInject    (x:Char) : Char_Expre = x; (*BAD NAMING!*)
    
    fun to_expre (x:Char) : Char_Expre = x;
    fun of_expre (x:Char_Expre) : Char = x; (* since Char is just an Enumeration, it is possible *)
  end
end;

*)
(*
end;
*)
(*-----------------------------*)



(*
Example of extension of a signature and a structure:
====================
signature MYCHAR =
sig
  include CHAR;
  eqtype t;
  eqtype expre;
end


structure MyChar : MYCHAR =
struct
  open Char;
  type t = char;
  type expre = t;
end


*)

***)



