(* program/shared/html/sign_links.ML: the links of the signs in the formulas of NBGT, BASE and MKTDS. Their printers (nbgt_print.ML,
   base_print.ML, mktds_print.ML) return plain text, and each sign of that text means one thing; so a table of the system says which entry a
   sign leads to, and the printers, which other programs use too, stay as they are.
   [WHY] The theory files have no such table: type_theory_pages.ML marks a sign where it prints it (marked_signs.ML), because there one sign
   may stand for different symbols. In this text only brackets do: {x | P}, {a, b} and {a} are three terms, f[a] is an image and p[t/x] a
   substitution. They are told apart by what stands between them.
   The outline of the library Selector proofs does the same in tools/library_outlines.py. Loaded by minimal_system_pages.ML. *)

structure SignLinks =
struct
local
  structure M = MarkedSigns
in
  (* signs: (Unicode, ASCII, meaning, title). names: the entry of an identifier that stands before a parenthesis, or alone if it is in constants.
     quantifiers: (Unicode, ASCII, entry, the entry with a class, "for all x in A", the entry over sets, "for all x set"). exists: what the
     sign of existence means, which is no entry where it is an abbreviation.
     brackets: the entries of {x | P}, {a, b}, {a} and f[a], "" for none *)
  type table =
    {signs : (string * string * M.meaning * string) list, names : string -> string option, constants : string list,
     quantifiers : (string * string * string * string * string) list, exists : M.meaning,
     brackets : {class : string, pair : string, single : string, image : string}}

  (* the signs that every one of these systems has *)
  val turnstile = (g_right_tack, "|-", M.Page "glossary/math.html#derivation", "is derived")
  val is_defined_as = (":=", ":=", M.Page "glossary/math.html#definition", "stands for")

  (* The signs of logic and of classes in NBGT, BASE and MKTDS. connective: the entry of a connective, or the page that explains it where the
     system has only implication and falsity. *)
  fun class_signs {connective : string -> M.meaning, forall_in, forall_sets, exists_in} =
    {signs =
       [is_defined_as, turnstile, (s_in, "in", M.Entry "membership", "is an element of"),
        (g_not_an_element_of, "notin", M.Entry "membership", "is not an element of"), (s_neq, "/=", M.Entry "equality", "is not equal to"),
        ("=", "=", M.Entry "equality", "is equal to"), (s_bot, "Bot", M.Entry "falsity", "falsity"), (s_impl, "-->", M.Entry "implication", "implies"),
        (s_iff, "<-->", connective "equivalence", "if and only if"), (s_and, "/\\", connective "conjunction", "and"),
        (s_or, "\\/", connective "disjunction", "or"), (s_neg, "~", connective "negation", "not"),
        (g_n_ary_logical_and, "/\\", connective "conjunction", "all of"), (g_n_ary_logical_or, "\\/", connective "disjunction", "one of"),
        (g_subset_of_or_equal_to, "c=", M.Entry "Subclass", "is a subclass of"),
        (g_math_left_angle_bracket, "<", M.Entry "pair", "ordered pair"), (g_math_right_angle_bracket, ">", M.Entry "pair", "ordered pair"),
        (s_empty_set, "EmptySet", M.Entry "empty_class", "the empty class"), (s_omega, "omega", M.Entry "omega", "the natural numbers"),
        (s_union, "Union ", M.Entry "union", "the union of"), (s_pow, "Power ", M.Entry "power", "the subsets of"),
        (s_eps_set, "choice", M.Entry "choice", "global choice")],
     quantifiers = [(g_for_all, "forall ", "forall", forall_in, forall_sets), (s_exis, "exists ", "exists", exists_in, "")],
     exists = connective "exists"}
  (* the connectives of a system that has only implication, falsity and the universal quantifier *)
  fun abbreviated (_ : string) = M.Page "glossary/math.html#abbreviated-connectives"

  fun is_letter c = Char.isAlphaNum c orelse c = #"_"
  fun bare sign = String.concat (String.tokens Char.isSpace sign)

  fun link ({signs, names, constants, quantifiers, exists, brackets} : table) text =
    let
      val signs = List.map (fn (u, a, m, t) => (bare u, a, m, t)) signs
      val quantifiers = List.map (fn (u, a, e, b, s) => (bare u, a, e, b, s)) quantifiers
      val n = size text
      fun from i = String.extract (text, i, NONE)
      fun starts i s = i + size s <= n andalso String.substring (text, i, size s) = s
      fun char i = String.sub (text, i)
      fun word_end i = if i < n andalso is_letter (char i) then word_end (i + 1) else i
      fun quoted_end q i = if i >= n then n else if char i = q then i + 1 else quoted_end q (i + 1)
      (* the end of a list of bits, '01'b, whose first bit is at i: its b is no variable *)
      fun bits_end i = if i < n andalso (char i = #"0" orelse char i = #"1") then bits_end (i + 1) else if starts i "'b" then i + 2 else 0
      fun entry e title (u, a) = if e = "" then u else M.sign {unicode = u, ascii = a, meaning = M.Entry e, title = title}
      (* the place of the bracket that closes the one before i, and whether one of the characters stands between them, outside inner brackets *)
      fun closing i depth found =
        if i >= n then NONE
        else
          let val c = char i in
            if Char.contains "([{" c then closing (i + 1) (depth + 1) found
            else if Char.contains ")]}" c then if depth = 0 then SOME (i, found) else closing (i + 1) (depth - 1) found
            else closing (i + 1) depth (if depth = 0 then c :: found else found)
          end
      fun has c found = List.exists (fn d => d = c) found
      (* the pair of angles is a sign of several bytes, and its comma is none of the brackets around it *)
      fun angles i =
        if starts i g_math_left_angle_bracket then 1 else if starts i g_math_right_angle_bracket then ~1 else 0
      fun comma_outside i stop depth =
        i < stop andalso
        (if char i = #"," andalso depth = 0 then true
         else comma_outside (i + 1) stop
                (depth + angles i + (if Char.contains "([{" (char i) then 1 else if Char.contains ")]}" (char i) then ~1 else 0)))
      (* the end of the scope of a binder at i: the bracket that closes the one around it, or a comma of the list in which it stands *)
      fun scope_end i depth =
        if i >= n then n
        else
          let val c = char i in
            if depth = 0 andalso (c = #"," orelse Char.contains ")]}" c) then i
            else scope_end (i + 1) (depth + angles i + (if Char.contains "([{" c then 1 else if Char.contains ")]}" c then ~1 else 0))
          end
      (* scope: the bound variables, the innermost first, with the numbers of their binders and the ends of their scopes *)
      fun variable scope i w =
        case List.find (fn (x, _, stop) => x = w andalso i < stop) scope of SOME (_, k, _) => M.variable (M.Bound k) w | NONE => w
      fun declared scope i w =
        case M.bind [] w of (shown, (_, k) :: _) => (shown, (w, k, scope_end (i + size w) 0) :: scope) | _ => raise Fail "sign_links.ML: a binder has a number"
      (* ends: the closing brackets that are still to come, with their entries; after_term: the last piece was a term *)
      fun go i ends scope after_term =
        if i >= n then []
        else
          case List.find (fn (j, _) => j = i) ends of
              SOME (_, e) => let val c = String.str (char i) in entry e "" (c, c) :: go (i + 1) ends scope true end
            | NONE =>
          let val c = char i in
            if c = #"'" andalso bits_end (i + 1) > 0 then let val j = bits_end (i + 1) in String.substring (text, i, j - i) :: go j ends scope true end
            else if c = #"\"" then let val j = quoted_end c (i + 1) in String.substring (text, i, j - i) :: go j ends scope true end
            else if is_letter c then
              let
                val j = word_end i
                val w = String.substring (text, i, j - i)
                val called = j < n andalso char j = #"("
              in
                case (if called orelse List.exists (fn k => k = w) constants then names w else NONE) of
                    NONE => variable scope i w :: go j ends scope true
                  | SOME e =>
                      entry e "" (w, w) ::
                      (case if called then closing (j + 1) 0 [] else NONE of
                           SOME (k, _) => entry e "" ("(", "(") :: go (j + 1) ((k, e) :: ends) scope false
                         | NONE => go j ends scope true)
              end
            else if c = #"{" then
              (case closing (i + 1) 0 [] of
                   NONE => "{" :: go (i + 1) ends scope false
                 | SOME (k, found) =>
                     let val e = if has #"|" found then #class brackets else if comma_outside (i + 1) k 0 then #pair brackets else #single brackets
                         (* {x | P} binds x *)
                         val j = word_end (i + 1)
                     in if has #"|" found andalso j > i + 1 andalso String.isPrefix " |" (from j)
                        then let val (x, inner) = declared scope (i + 1) (String.substring (text, i + 1, j - i - 1))
                             in entry e "" ("{", "{") :: x :: " " :: entry e "" ("|", "|") :: go (j + 2) ((k, e) :: ends) inner false end
                        else entry e "" ("{", "{") :: go (i + 1) ((k, e) :: ends) scope false end)
            else if c = #"[" andalso after_term then
              (case closing (i + 1) 0 [] of
                   SOME (k, found) => if has #"/" found then "[" :: go (i + 1) ends scope false
                                      else entry (#image brackets) "" ("[", "[") :: go (i + 1) ((k, #image brackets) :: ends) scope false
                 | NONE => "[" :: go (i + 1) ends scope false)
            else
              case List.find (fn (u, _, _, _, _) => starts i u) quantifiers of
                  SOME (u, a, e, bounded, sets) =>
                    let
                      val j = i + size u
                      val k = word_end j
                      val rest = if k < n then from k else ""
                      val e = if bounded <> "" andalso String.isPrefix (" " ^ bare s_in) rest then bounded
                              else if sets <> "" andalso String.isPrefix " set." rest then sets else e
                      val unique = e = "exists" andalso j < n andalso char j = #"!"
                      val start = if unique then j + 1 else j
                      val stop = word_end start
                      val (x, inner) = if stop > start then declared scope start (String.substring (text, start, stop - start)) else ("", scope)
                      val meaning = if unique then M.Entry "exists_unique" else if e = "exists" then exists else M.Entry e
                    in M.sign {unicode = if unique then u ^ "!" else u, ascii = if unique then "exists! " else a, meaning = meaning, title = ""} ::
                       x :: go stop ends inner true end
                | NONE =>
              case List.find (fn (u, _, _, _) => starts i u) signs of
                  SOME (u, a, m, t) => M.sign {unicode = u, ascii = a, meaning = m, title = t} :: go (i + size u) ends scope (u = g_math_right_angle_bracket)
                | NONE => String.str c :: go (i + 1) ends scope (c = #")")
          end
    in String.concat (go 0 [] [] false) end

  (* The words and letters that link has left as text, for a system whose statements are schemes (MKTDS): a second pass over its result.
     phrases: (words, meaning, title), found only between two places that are no letters; the first that fits counts, so a longer one stands
     before its beginning. letters: what a name that no binder declares stands for, a metavariable; an index such as the one of P1 belongs to it.
     quoted: what "Bot" and '01'b are. substitution: what the signs of p[t/x] are. *)
  type wording = {phrases : (string * M.meaning * string) list, letters : string -> (M.meaning * string) option,
                  quoted : M.meaning * string, substitution : M.meaning * string}
  val indices = [s_sub_1, g_latin_subscript_small_k, g_latin_subscript_small_n]
  fun words ({phrases, letters, quoted, substitution} : wording) =
    let
      fun sign_of (meaning, title) shown = M.sign {unicode = shown, ascii = shown, meaning = meaning, title = title}
      fun outside text =
        let
          val n = size text
          fun char i = String.sub (text, i)
          fun starts i s = i + size s <= n andalso String.substring (text, i, size s) = s
          fun letter i = i >= 0 andalso i < n andalso is_letter (char i)
          fun word_end i = if letter i then word_end (i + 1) else i
          fun with_index i = case List.find (starts i) indices of SOME s => i + size s | NONE => i
          fun find_char c i = if i >= n then NONE else if char i = c then SOME i else find_char c (i + 1)
          fun part i j = String.substring (text, i, j - i)
          fun fits i (s, _, _) = starts i s andalso not (letter (i - 1) andalso is_letter (String.sub (s, 0)))
                                 andalso not (letter (i + size s) andalso is_letter (String.sub (s, size s - 1)))
          (* inside: between the brackets of a substitution *)
          fun go i inside =
            if i >= n then []
            else
              case List.find (fits i) phrases of
                  SOME (s, meaning, title) => sign_of (meaning, title) s :: go (i + size s) inside
                | NONE =>
              if letter i then
                let val j = word_end i
                in case letters (part i j) of
                       SOME m => let val k = with_index j in sign_of m (part i k) :: go k inside end
                     | NONE => part i j :: go j inside end
              else
                case char i of
                    #"\"" => (case find_char #"\"" (i + 1) of
                                 SOME j => sign_of quoted (part i (j + 1)) :: go (j + 1) inside | NONE => part i n :: [])
                  | #"'" => (case find_char #"'" (i + 1) of
                                 SOME j => if starts j "'b" then sign_of quoted (part i (j + 2)) :: go (j + 2) inside else "'" :: go (i + 1) inside
                               | NONE => "'" :: go (i + 1) inside)
                  | #"[" => (case (find_char #"/" i, find_char #"]" i) of
                                 (SOME j, SOME k) => if j < k then sign_of substitution "[" :: go (i + 1) true else "[" :: go (i + 1) inside
                               | _ => "[" :: go (i + 1) inside)
                  | c => (if inside andalso (c = #"/" orelse c = #"]") then sign_of substitution (String.str c) else String.str c) ::
                         go (i + 1) (inside andalso c <> #"]")
        in String.concat (go 0 false) end
    in M.replaced outside M.sign end
end
end;
