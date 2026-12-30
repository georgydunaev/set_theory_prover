(* program/shared/html/marked_signs.ML: a printed formula whose signs say what they are.

   A printer of formulas returns one string (minimal_system_pages.ML, obt/site/type_theory_pages.ML). A sign that has an ASCII form
   of its own, an entry that explains it or a binder is written with the function sign, which puts these beside the Unicode form
   between control characters. The page, the plain text and the ASCII form are all read from this one string.

   [WHY] As in mktd3/site/formula_signs.ML, the case that prints a sign says what it is, and nothing is guessed from the letters
   afterwards. Here it is a string and no tree, so a printer that marks nothing works as before (shared/libs/marked_names.ML does the
   same for the names of variables). A formula in a field of an entry page is marked as a whole (formula, names), because only the
   page knows the way from it to the other pages.
   Loaded by minimal_system_pages.ML, after displayed_names.ML. *)

structure MarkedSigns =
struct
  (* Page: the path of a page from the root of the site, for a sign that belongs to no entry, such as the turnstile *)
  datatype meaning = Plain | Entry of string | Page of string | Declared of int | Bound of int

  val (first, between, last) = (Char.chr 3, Char.chr 4, Char.chr 5)
  val (open_field, close_field) = (Char.chr 6, Char.chr 7)
  fun has mark s = Char.contains s mark
  val is_marked = has first

  fun meaning_text m = case m of Plain => "" | Entry e => "e" ^ e | Page p => "p" ^ p | Declared n => "d" ^ Int.toString n | Bound n => "b" ^ Int.toString n
  fun meaning_of s =
    if s = "" then Plain
    else
      let val rest = String.extract (s, 1, NONE)
      in case String.sub (s, 0) of
             #"e" => Entry rest | #"p" => Page rest | #"d" => Declared (valOf (Int.fromString rest)) | _ => Bound (valOf (Int.fromString rest)) end

  fun sign {unicode, ascii, meaning, title} =
    String.str first ^ String.concatWith (String.str between) [meaning_text meaning, title, ascii, unicode] ^ String.str last

  (* outside: what becomes of the text between the signs; one: of a sign *)
  fun replaced outside one s =
    let
      fun piece p =
        let val (x, rest) = Substring.splitl (fn c => c <> last) (Substring.full p)
        in (case String.fields (fn c => c = between) (Substring.string x) of
                [meaning, title, ascii, unicode] => one {meaning = meaning_of meaning, title = title, ascii = ascii, unicode = unicode}
              | _ => raise Fail "marked_signs.ML: a sign has four parts") ^
           outside (Substring.string (Substring.triml 1 rest)) end
    in case String.fields (fn c => c = first) s of
           before_ :: pieces => outside before_ ^ String.concat (List.map piece pieces)
         | [] => ""
    end

  val plain = replaced DisplayedNames.plain (DisplayedNames.plain o #unicode)
  val ascii = replaced DisplayedNames.plain #ascii

  (* The variables in scope, the innermost first, with the numbers of their binders. bind: the variable where it is declared, and the scope
     behind it; use: the variable at another place, a link to its declaration. Every number is given once. *)
  type scope = (string * int) list
  val binders = ref 0
  fun variable meaning x =
    let val name = hd (String.fields (fn c => c = #"%") x)      (* a binder that obt_type_checker.ML opened has a % in its name *)
    in sign {unicode = DisplayedNames.mark name, ascii = name, meaning = meaning, title = ""} end
  fun bind (scope : scope) x = let val n = !binders in binders := n + 1; (variable (Declared n) x, (x, n) :: scope) end
  fun use_of (scope : scope) x =
    case List.find (fn (y, _) => y = x) scope of SOME (_, n) => variable (Bound n) x | NONE => variable Plain x

  (* What address makes of a Page: the way from a page to the root of the site, and the path. *)
  val page_prefix = "site:"
  fun site_page up name = if String.isPrefix page_prefix name then SOME (up ^ String.extract (name, size page_prefix, NONE)) else NONE

  (* address: of the page or row of an entry, if there is one, or of a Page, whose path follows page_prefix. with_ascii: the elements carry their ASCII forms *)
  fun html_with with_ascii (address : string -> string option) =
    let
      fun id n = "term-binding-" ^ Int.toString n
      fun one {unicode, ascii, meaning, title} =
        let
          val shown = DisplayedNames.html unicode
          val attributes = (if title = "" then [] else [htAttr "title" title]) @
                           (if with_ascii andalso ascii <> unicode then [htAttr "data-ascii" (html_escape ascii)] else [])
          fun link href = htAA ([htAttr "href" href, htAttr "class" "sym-link"] @ attributes) shown
          fun other more = if null more then shown else htSpanA more shown
        in
          case meaning of
              Plain => other attributes
            | Entry e => (case address e of SOME href => link href | NONE => other attributes)
            | Page p => (case address (page_prefix ^ p) of SOME href => link href | NONE => other attributes)
            | Bound n => link ("#" ^ id n)
            | Declared n => other (htAttr "id" (id n) :: attributes)
        end
    in replaced DisplayedNames.html one end
  val html = html_with false

  (* a formula, or names of entries, in a field *)
  fun field kind text = String.str open_field ^ kind ^ text ^ String.str close_field
  val formula = field "f"
  val names = field "n"
  (* the html of a value of a field: its formulas in Unicode and in ASCII.
     The ASCII form is written as text; js/formula_display.js of the site gives it the links of the Unicode form. *)
  val pairs = ref 0
  (* signs: what marks the signs of a formula that has no marked ones yet, see sign_links.ML *)
  fun field_html signs address value =
    if not (has open_field value) then value
    else
      let
        fun one text =
          let val body = String.extract (text, 1, NONE)
          in
            if String.isPrefix "n" text then html address body
            else
              let val body = if is_marked body then body else signs body in
              if not (is_marked body) then htDivA [htAttr "class" "formula-unicode"] (DisplayedNames.html body)
              else
              let val id = "signs-" ^ Int.toString (!pairs) before pairs := !pairs + 1
              in htDivA [htAttr "class" "formula-unicode"] (htSpanA [htAttr "id" id] (html_with true address body)) ^
                 htDivA [htAttr "class" "formula-ansii"] (htCode (htSpanA [htAttr "data-signs" id] (html_escape (ascii body)))) end
              end
          end
        fun piece p =
          let val (x, rest) = Substring.splitl (fn c => c <> close_field) (Substring.full p)
          in one (Substring.string x) ^ Substring.string (Substring.triml 1 rest) end
      in case String.fields (fn c => c = open_field) value of
             before_ :: pieces => before_ ^ String.concat (List.map piece pieces)
           | [] => "" end
end;
