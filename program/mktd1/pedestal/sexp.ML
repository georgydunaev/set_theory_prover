(** Sexp: the canonical serial form of syntax (terms, formulas, proofs, contexts).

  t ::= SAtom string | SNode (tag, [t, ...])

The generated Codec (mktd1/pedestal/codec.ML) maps every AST value to an Sexp.t injectively:
each constructor C becomes SNode ("C", its arguments). Hence

  compare          a strict total order on Sexp.t (atoms first, then by tag, then the
                   arguments lexicographically, a proper prefix first);
  compareBy enc    the global syntactic order on any type with an encoder enc;
  toString         the text form, one line, "(Tag arg ...)" with atoms in quotes;
  fromString       its inverse; anything that is not exactly such a text raises Codec.

Text: tags are [A-Za-z0-9_']+, atoms are quoted, and the quote, the backslash and every
byte outside 32..126 inside an atom are written as a backslash and three decimal digits,
so the text is ASCII and does not depend on the platform's string escapes.
**)
structure Sexp = struct

datatype t = SAtom of string | SNode of string * t list ;

exception Codec of string ;

fun compare (SAtom a, SAtom b) = String.compare (a, b)
  | compare (SAtom _, SNode _) = LESS
  | compare (SNode _, SAtom _) = GREATER
  | compare (SNode (f, xs), SNode (g, ys)) =
      (case String.compare (f, g) of EQUAL => compareList (xs, ys) | r => r)
and compareList ([], []) = EQUAL
  | compareList ([], _) = LESS
  | compareList (_, []) = GREATER
  | compareList (x :: xs, y :: ys) =
      (case compare (x, y) of EQUAL => compareList (xs, ys) | r => r) ;

fun compareBy (enc : 'a -> t) ((x, y) : 'a * 'a) : order = compare (enc x, enc y) ;

(** Encoders and decoders of the base types, used by the generated Codec. **)
fun string (s : string) = SAtom s ;
fun char (c : char) = SAtom (String.str c) ;
fun bool (b : bool) = SNode (if b then "true" else "false", []) ;
fun int (i : int) = SAtom (Int.toString i) ;
fun list f l = SNode ("list", List.map f l) ;
fun option _ NONE = SNode ("NONE", [])
  | option f (SOME x) = SNode ("SOME", [f x]) ;

fun to_string (SAtom s) = s
  | to_string _ = raise Codec "string" ;
fun to_char (SAtom s) = if String.size s = 1 then String.sub (s, 0) else raise Codec "char"
  | to_char _ = raise Codec "char" ;
fun to_bool (SNode ("true", [])) = true
  | to_bool (SNode ("false", [])) = false
  | to_bool _ = raise Codec "bool" ;
fun to_int (SAtom s) =
      (case Int.fromString s of
         SOME i => if Int.toString i = s then i else raise Codec "int"
       | NONE => raise Codec "int")
  | to_int _ = raise Codec "int" ;
fun to_list f (SNode ("list", xs)) = List.map f xs
  | to_list _ _ = raise Codec "list" ;
fun to_option _ (SNode ("NONE", [])) = NONE
  | to_option f (SNode ("SOME", [x])) = SOME (f x)
  | to_option _ _ = raise Codec "option" ;

(** Text form. **)
val quote = Char.chr 34 ;
val backslash = Char.chr 92 ;

fun plain c = Char.ord c >= 32 andalso Char.ord c <= 126
              andalso c <> quote andalso c <> backslash ;

fun escape c =
  if plain c then String.str c
  else let val n = Char.ord c
           fun d k = String.str (Char.chr (48 + (n div k) mod 10))
       in String.str backslash ^ d 100 ^ d 10 ^ d 1 end ;

fun toString (SAtom s) = String.str quote ^ String.translate escape s ^ String.str quote
  | toString (SNode (f, xs)) =
      "(" ^ String.concat (f :: List.map (fn x => " " ^ toString x) xs) ^ ")" ;

fun tagChar c = Char.isAlphaNum c orelse c = #"_" orelse c = #"'" ;

fun fromString (s : string) : t =
let
  val n = String.size s
  fun at i = if i < n then String.sub (s, i) else raise Codec "text: unexpected end"
  fun skip i = if i < n andalso Char.isSpace (String.sub (s, i)) then skip (i + 1) else i
  fun digit i = let val c = at i in
                  if Char.isDigit c then Char.ord c - 48 else raise Codec "text: escape"
                end
  fun atom i acc =
    let val c = at i in
      if c = quote then (SAtom (String.implode (List.rev acc)), i + 1)
      else if c = backslash then
        let val v = 100 * digit (i + 1) + 10 * digit (i + 2) + digit (i + 3) in
          if v > 255 then raise Codec "text: escape"
          else atom (i + 4) (Char.chr v :: acc)
        end
      else if plain c then atom (i + 1) (c :: acc)
      else raise Codec "text: unescaped character"
    end
  fun tag i j = if j < n andalso tagChar (String.sub (s, j)) then tag i (j + 1)
                else if j = i then raise Codec "text: tag" else (String.substring (s, i, j - i), j)
  fun term i =
    let val i = skip i val c = at i in
      if c = quote then atom (i + 1) []
      else if c = #"(" then
        let val (f, j) = tag (i + 1) (i + 1)
            fun args j acc =
              let val j = skip j in
                if at j = #")" then (SNode (f, List.rev acc), j + 1)
                else let val (x, k) = term j in args k (x :: acc) end
              end
        in args j [] end
      else raise Codec "text: expected a term"
    end
  val (x, i) = term 0
in
  if skip i = n then x else raise Codec "text: trailing characters"
end ;

end ;
