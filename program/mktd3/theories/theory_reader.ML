(**
  set_theory_prover/program/mktd3/theories/theory_reader.ML
  PLAN 11 step 2 (#8420): read MKTD3 theory-file text back into DependentSyntax.Term values.
  The text is that of the step-1 export (export_theory_file.ML): blocks
      Thm NAME : TERM
        := TERM;
  with TERM printed by DependentSyntax.termToString. Grammar and invariants:
  theory_reader.ML.dev.md. Checked against the printer for every record by
  check_theory_roundtrip.ML (tools/mktd3_theory_export.sh --check).

  [WHY] The reader is untrusted: it only builds terms, and the pedestal checks them as it checks the
  SML records. It inverts termToString exactly, so it has no notation of its own.
  [WHY] termToString prints a variable and a constant the same way; a name bound by an enclosing
  Pi, Sigma, fn or let is read as Var, any other name as Const.
  [WHY] termToString reserves no word: a binder may name its variable W or Set. So scope comes
  first: a bound word is a variable, also where it spells a keyword or a sort; a word in the
  place of a binder's name is a name.
**)

structure TheoryReader =
struct
  open DependentSyntax

  exception TheoryReadError of string

  datatype Token =
      LPar | RPar | Comma | Colon | Assign | Arrow | DArrow | Star | Equals | Semi
    | Word of string
    | Num of IntInf.int

  fun tokenText (t : Token) : string =
    case t of
        LPar => "(" | RPar => ")" | Comma => "," | Colon => ":" | Assign => ":="
      | Arrow => "->" | DArrow => "=>" | Star => "*" | Equals => "=" | Semi => ";"
      | Word w => w | Num n => IntInf.toString n

  (* [WHY] No %: the pedestal names the parameters of a definition %0, %1, ..., and printed text shall not mix them with names of the file (GitHub #316). *)
  fun isNameChar (c : char) : bool =
    Char.isAlphaNum c orelse c = #"_" orelse c = #"'"

  fun allDigits (s : string) : bool = List.all Char.isDigit (String.explode s)

  (* Lines that start with # are comments. *)
  fun tokenize (text : string) : Token vector =
    let
      (* [WHY] A vector: in a program made from the translation of this file, String.sub looks through the string from its beginning. *)
      val chars = Vector.fromList (String.explode text)
      val n = Vector.length chars
      fun at i = Vector.sub (chars, i)
      fun between i j = String.implode (List.tabulate (j - i, fn k => at (i + k)))
      fun skipLine i = if i >= n orelse at i = #"\n" then i else skipLine (i + 1)
      fun word i j = if j < n andalso isNameChar (at j) then word i (j + 1) else j
      (* the end of a name of a variable like \Gamma_1 or A_{ij}, from the place j in it; DisplayName.check decides whether it is well formed *)
      fun newName j =
        if j >= n then j
        else if isNameChar (at j) then newName (j + 1)
        else if at j = #"{" andalso at (j - 1) = #"_" then
          let fun close k = if k < n andalso isNameChar (at k) then close (k + 1) else if k < n andalso at k = #"}" then k + 1 else k
          in newName (close (j + 1)) end
        else j
      fun go i lineStart acc =
        if i >= n then Vector.fromList (List.rev acc)
        else
          let val c = at i
          in
            if c = #"\n" then go (i + 1) true acc
            else if Char.isSpace c then go (i + 1) lineStart acc
            else if c = #"#" andalso lineStart then go (skipLine i) true acc
            else if c = #"(" then go (i + 1) false (LPar :: acc)
            else if c = #")" then go (i + 1) false (RPar :: acc)
            else if c = #"," then go (i + 1) false (Comma :: acc)
            else if c = #"*" then go (i + 1) false (Star :: acc)
            else if c = #";" then go (i + 1) false (Semi :: acc)
            else if c = #":" then
              if i + 1 < n andalso at (i + 1) = #"=" then go (i + 2) false (Assign :: acc)
              else go (i + 1) false (Colon :: acc)
            else if c = #"=" then
              if i + 1 < n andalso at (i + 1) = #">" then go (i + 2) false (DArrow :: acc)
              else go (i + 1) false (Equals :: acc)
            else if c = #"-" andalso i + 1 < n andalso at (i + 1) = #">" then
              go (i + 2) false (Arrow :: acc)
            else if c = #"\\" orelse (isNameChar c andalso newName i > word i i) then
              let
                val j = newName (i + 1)
                val s = between i j
              in go j false (Word (DisplayName.check s handle DisplayName.Malformed m => raise TheoryReadError m) :: acc) end
            else if isNameChar c then
              let
                val j = word i i
                val s = between i j
                val tok = if allDigits s then Num (valOf (IntInf.fromString s)) else Word s
              in go j false (tok :: acc) end
            else raise TheoryReadError ("unexpected character " ^ String.str c ^
                                        " at offset " ^ Int.toString i)
          end
    in go 0 true [] end

  (* Keywords that start a parenthesised form, with their number of arguments. *)
  val keywordArity : (string * int) list =
    [("Sum", 2), ("inl", 3), ("inr", 3), ("sum_rec", 6), ("Tree", 1), ("leaf", 2),
     ("branch", 3), ("W", 2), ("sup", 4), ("wrec", 5), ("tree_rec", 5), ("List", 1),
     ("nil", 1), ("cons", 3), ("list_rec", 5), ("succ", 1), ("Id", 3), ("fst", 1),
     ("snd", 1), ("transport", 6), ("refl", 1), ("nat_rec", 4)]

  fun lookup (k : string) (l : (string * int) list) : int option =
    case List.find (fn (k', _) => k' = k) l of SOME (_, a) => SOME a | NONE => NONE

  fun build (k : string) (args : Term list) : Term =
    case (k, args) of
        ("Sum", [a, b]) => TSum (a, b)
      | ("inl", [a, b, x]) => InL (a, b, x)
      | ("inr", [a, b, x]) => InR (a, b, x)
      | ("sum_rec", [a, b, p, l, r, v]) => SumRec (a, b, p, l, r, v)
      | ("Tree", [a]) => TTree a
      | ("leaf", [a, x]) => Leaf (a, x)
      | ("branch", [a, l, r]) => Branch (a, l, r)
      | ("W", [a, b]) => TW (a, b)
      | ("sup", [a, b, x, s]) => Sup (a, b, x, s)
      | ("wrec", [a, b, p, e, t]) => WRec (a, b, p, e, t)
      | ("tree_rec", [a, p, l, b, t]) => TreeRec (a, p, l, b, t)
      | ("List", [a]) => TList a
      | ("nil", [a]) => Nil a
      | ("cons", [a, h, t]) => Cons (a, h, t)
      | ("list_rec", [a, p, b, s, t]) => ListRec (a, p, b, s, t)
      | ("succ", [n]) => Succ n
      | ("Id", [a, x, y]) => Id (a, x, y)
      | ("fst", [e]) => Fst e
      | ("snd", [e]) => Snd e
      | ("transport", [a, p, x, y, e, px]) => Transport (a, p, x, y, e, px)
      | ("refl", [x]) => Refl x
      | ("nat_rec", [p, b, s, t]) => NatRec (p, b, s, t)
      | _ => raise TheoryReadError ("keyword " ^ k ^ " with a wrong number of arguments")

  (* Words that are never names: termToString prints them for constructors. *)
  val reserved =
    ["Prop", "Class", "Nat", "let", "val", "in", "end", "Pi", "Sigma", "fn", "Thm",
     largeTypeWord, smallTypeWord, setSortWord] @ List.map #1 keywordArity

  fun isReserved (w : string) : bool = List.exists (fn r => r = w) reserved

  (* what a text holds: the blocks of a theory file (name, statement, proof), or one closed term *)
  datatype Text = Blocks of (string * Term * Term) list | One of Term

  (* Reads the tokens of a text; pos is the index of the next token.
     [WHY] The result holds no function that uses pos: tools/sml_to_obt.py translates this reader to a theory file, and it has no form
     for a function that keeps a reference after its declaration has ended. *)
  fun parsed (inBlocks : bool) (toks : Token vector) : Text =
    let
      val pos = ref 0
      fun peek () = if !pos < Vector.length toks then SOME (Vector.sub (toks, !pos)) else NONE
      fun next () =
        case peek () of
            SOME t => (pos := !pos + 1; t)
          | NONE => raise TheoryReadError "unexpected end of text"
      fun fail what =
        raise TheoryReadError ("expected " ^ what ^ " at token " ^ Int.toString (!pos) ^
                               (case peek () of SOME t => " (found " ^ tokenText t ^ ")"
                                              | NONE => " (end of text)"))
      fun expect (t : Token) = if peek () = SOME t then ignore (next ()) else fail (tokenText t)
      fun expectWord (w : string) = if peek () = SOME (Word w) then ignore (next ()) else fail w
      fun name () = case next () of Word w => w | _ => (pos := !pos - 1; fail "a name")
      fun isBound (bound : string list) (w : string) = List.exists (fn b => b = w) bound
      fun number () = case next () of Num n => n | _ => (pos := !pos - 1; fail "a number")

      (* term : a name, a number, a sort, LargeType/SmallType n, let ... end, or ( inner ) *)
      fun term (bound : string list) : Term =
        case next () of
            Num n => NatLit n
          | Word w =>
              if isBound bound w then Var w else wordTerm bound w
          | LPar => let val t = inner bound in expect RPar; t end
          | _ => (pos := !pos - 1; fail "a term")

      (* a word that is not bound: a sort, LargeType/SmallType n, let ... end, or a constant *)
      and wordTerm (bound : string list) (w : string) : Term =
        case w of
            "Prop" => TProp
          | "Class" => TClass
          | "Nat" => TNat
          | "let" =>
              let
                val _ = expectWord "val"
                val x = name ()
                val _ = expect Colon
                val ty = term bound
                val _ = expect Equals
                val e1 = term bound
                val _ = expectWord "in"
                val e2 = term (x :: bound)
                val _ = expectWord "end"
              in Let (x, ty, e1, e2) end
          | _ =>
              if w = largeTypeWord then Universe (number ())
              else if w = smallTypeWord then SmallUniverse (number ())
              else if w = setSortWord then TSet
              else if isReserved w then (pos := !pos - 1; fail "a term")
              else Const w

      (* the inside of a parenthesised term *)
      and inner (bound : string list) : Term =
        case peek () of
            SOME (Word w) => if isBound bound w then pairOrApp bound else head bound w
          | _ => pairOrApp bound

      (* a parenthesised term that starts with an unbound word: a binder, a keyword form, or a
         pair or application whose first term is that word *)
      and head (bound : string list) (w : string) : Term =
        case w of
            "Pi" => binder bound Arrow Pi
          | "Sigma" => binder bound Star Sigma
          | "fn" => binder bound DArrow Lam
          | _ =>
              (case lookup w keywordArity of
                   SOME n => (ignore (next ()); build w (List.tabulate (n, fn _ => term bound)))
                 | NONE => pairOrApp bound)

      (* Pi (x : A) -> B, Sigma (x : A) * B, fn (x : A) => e; x is bound in the body.
         [WHY] PLAN 11 step 4: written sources (.mktd3 term layer) also use the abbreviations
         Pi (x y : A) (z : C) -> B, one binder per name, nested from the left; each type is read in
         the scope of the names before its group. termToString prints one name per group. *)
      and binder bound (sep : Token) (mk : string * Term * Term -> Term) : Term =
        let
          val _ = next ()
          fun names acc = case peek () of SOME (Word _) => names (name () :: acc) | _ => List.rev acc
          fun groups bound acc =
            if peek () = SOME LPar then
              let
                val _ = next ()
                val xs = names []
                val _ = if List.null xs then fail "a name" else ()
                val _ = expect Colon
                val a = term bound
                val _ = expect RPar
              in groups (List.rev xs @ bound) (acc @ List.map (fn x => (x, a)) xs) end
            else (bound, acc)
          val _ = if peek () = SOME LPar then () else fail (tokenText LPar)
          val (inner, bs) = groups bound []
          val _ = expect sep
          val b = term inner
        in List.foldr (fn ((x, a), body) => mk (x, a, body)) b bs end

      (* (e1, e2), or (e1 e2 ... en), the application nested from the left *)
      and pairOrApp bound : Term =
        let
          val e1 = term bound
          fun apps f = if peek () = SOME RPar then f else apps (App (f, term bound))
        in
          if peek () = SOME Comma then (ignore (next ()); Pair (e1, term bound))
          else apps (App (e1, term bound))
        end

      (* theory : { Thm NAME : TERM := TERM ; } *)
      fun theory () : (string * Term * Term) list =
        let
          fun loop acc =
            case peek () of
                NONE => List.rev acc
              | SOME _ =>
                  let
                    val _ = expectWord "Thm"
                    val n = case next () of Word w => w | _ => (pos := !pos - 1; fail "a theorem name")
                    val _ = expect Colon
                    val st = term []
                    val _ = expect Assign
                    val pr = term []
                    val _ = expect Semi
                  in loop ((n, st, pr) :: acc) end
        in loop [] end

      fun wholeTerm () : Term =
        let val t = term [] in if peek () = NONE then t else fail "end of text" end
    in if inBlocks then Blocks (theory ()) else One (wholeTerm ()) end

  fun oneTerm (toks : Token vector) : Term =
    case parsed false toks of One t => t | Blocks _ => raise TheoryReadError "expected one term"

  (* The blocks of a theory file: name, statement, proof, in order. *)
  fun readTheory (text : string) : (string * Term * Term) list =
    case parsed true (tokenize text) of Blocks l => l | One _ => raise TheoryReadError "expected blocks"

  (* One closed term, as printed by termToString. *)
  fun readTerm (text : string) : Term = oneTerm (tokenize text)

  (* One closed term from tokens already read (the .mktd3 term layer splits a declaration first). *)
  fun readTokens (toks : Token vector) : Term = oneTerm toks
end;
