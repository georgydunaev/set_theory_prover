(* program/mktds/site/mktds_source_page.ML: a declaration of library.mktds, with its proof in steps, as html: coloured as a theory file
   (css/obelisk_pages.css of the site, .obt), and each word, sign and variable a link (Morty, 2026-12-31).
     a word or sign of the language -> its page (docs/reference/proof_words.txt)
     a rule, a cited entry, a symbol of the theory -> its entry; the address is "@" and its name (theory_file_proof in
       shared/html/minimal_system_pages.ML, which knows the pages)
     the name of a step, an assumption or a fixed variable -> the place that names it; a bound variable -> the place that binds it; a metavariable -> the glossary
   [WHY] It reads words and no formulas, as tools/view_obt.py does: it checks nothing, and a wrong link proves nothing.
   Load after shared/html/minimal_system_pages.ML and mktds_signs.ML. *)

structure MKTDSSourcePage =
struct
local
  datatype token = Space of string | Word of string | Text of string | Sign of string | Comment of string

  (* longer signs first *)
  val signs = ["<-->", "-->", "/\\", "\\/", ":=", "!="]
  fun is_letter c = Char.isAlphaNum c orelse c = #"_" orelse c = #"\\" orelse c = #"'"
  fun tokens s =
    if Substring.isEmpty s then []
    else
      let
        fun taken p wrap = let val (a, b) = Substring.splitl p s in wrap (Substring.string a) :: tokens b end
        val c = Substring.sub (s, 0)
      in
        if Char.isSpace c then taken Char.isSpace Space
        else if c = #"#" then taken (fn d => d <> #"\n") Comment
        else if c = #"\"" then
          let val (a, b) = Substring.splitl (fn d => d <> #"\"") (Substring.triml 1 s)
          in Text ("\"" ^ Substring.string a ^ "\"") :: tokens (Substring.triml 1 b) end
        else case List.find (fn sign => Substring.isPrefix sign s) signs of
                 SOME sign => Sign sign :: tokens (Substring.triml (size sign) s)
               | NONE => if is_letter c then taken is_letter Word else Sign (String.str c) :: tokens (Substring.triml 1 s)
      end

  fun member xs x = List.exists (fn y => y = x) xs
  fun span kind extra shown = htSpanA ((if kind = "" then [] else [htAttr "class" kind]) @ extra) (html_escape shown)
  fun link kind href shown = htAA ((if kind = "" then [] else [htAttr "class" kind]) @ [htAttr "href" href]) (html_escape shown)
  fun page entry = "../../words/mktds/" ^ entry ^ ".html"
  fun glossary entry = "../../glossary/mktds.html#" ^ entry

  (* the entry of a sign or word of the formulas *)
  val symbols = [("<-->", "equivalence"), ("-->", "implication"), ("/\\", "conjunction"), ("\\/", "disjunction"), ("~", "negation"), ("=", "equality"),
                 ("!=", "equality"), ("in", "membership"), ("notin", "membership"), ("Bot", "falsity"), ("forall", "forall"), ("exists", "exists"), ("set", "isSet")]
  val marks = [("(", "paren"), (")", "paren"), ("[", "bracket"), ("]", "bracket"), (":=", "becomes"), (":", "colon"), (";", "semicolon"), (",", "comma"),
               (".", "dot"), ("/", "bracket")]
  val conditions = [("different", "Distinct"), ("not", "NotFree"), ("free", "NotFree"), ("for", "FreeFor")]
  (* the words of proofs in blocks; what stands behind the first group is named by them *)
  val naming_words = ["fix", "assume", "suppose", "have", "obtain", "with", "calc", "case", "let"]
  val block_words = ["cases", "unfold", "show", "by", "derived", "opening"]
  val cited = [("scheme", ""), ("theorem", ""), ("axiom", ""), ("definition", "def_")]
  fun found table w = Option.map #2 (List.find (fn (x, _) => x = w) table)
in
  (* rules: the name of a rule and its address *)
  fun html (rules : (string * string) list) source =
    let
      val all = Vector.fromList (tokens (Substring.full source))
      val count = Vector.length all
      fun at i = if i < 0 orelse i >= count then Space "" else Vector.sub (all, i)
      (* the next token that is no space, from i on in the direction d *)
      fun beside d i = case at i of Space s => if i < 0 orelse i >= count then i else beside d (i + d) | _ => i
      fun next i = at (beside 1 (i + 1))
      fun before_ i = at (beside ~1 (i - 1))
      fun begins_line i = i = 0 orelse (case at (i - 1) of Space s => Char.contains s #"\n" | _ => false)
      (* the last token before i that is no space and no comment *)
      fun last_before i = case before_ i of Comment _ => last_before (beside ~1 (i - 1)) | t => t
      fun is_step i = next i = Sign "=" andalso member [Sign ";", Word "proof"] (last_before i)

      (* [WHY] A bound variable holds from its place to the end of the parentheses around it, so the names of each open parenthesis are kept. *)
      val scopes = ref [[]] : (string * int) list list ref
      val binding = ref ""          (* the quantifier whose variables are read *)
      val conditional = ref ""       (* behind `if`: the entry of the condition that is read *)
      (* One element for each open `proof`: the names given before it. [WHY] The names of an inner proof end with it. *)
      val proofs = ref [] : (string * int) list list ref
      val names = ref [] : (string * int) list ref     (* steps, assumptions and variables of the open proofs, the last first *)
      val closing = ref false       (* between `qed` and its semicolon *)
      val naming = ref false        (* behind a word of naming_words *)
      fun proving () = not (null (!proofs))
      fun open_scope () = scopes := [] :: !scopes
      fun close_scope () = case !scopes of _ :: (rest as _ :: _) => scopes := rest | _ => ()
      fun bind w i = case !scopes of names :: rest => scopes := ((w, i) :: names) :: rest | [] => ()
      fun binder w = Option.map #2 (List.find (fn (x, _) => x = w) (List.concat (!scopes)))
      fun outermost () = List.length (!scopes) = 1
      fun named w = Option.map #2 (List.find (fn (x, _) => x = w) (!names))
      fun variable_id i = "b-" ^ Int.toString i
      fun is_metavariable w = Char.isUpper (String.sub (w, 0)) andalso size w <= 2
      fun is_variable w = Char.isLower (String.sub (w, 0)) andalso CharVector.all (fn c => not (Char.isAlpha c)) (String.extract (w, 1, NONE))

      fun name i w = (names := (w, i) :: !names; span (if is_variable w then "bound" else "") [htAttr "id" (variable_id i)] w)
      fun begin_proof () = (proofs := !names :: !proofs; conditional := ""; naming := false; scopes := [[]])
      fun word i w =
        if not (proving ()) andalso begins_line i andalso member ["theory", "use", "scheme", "theorem", "definition", "proof", "if", "discouraged"] w then
          (if w = "proof" then begin_proof () else if w = "if" then conditional := "in" else (); link "keyword" (page w) w)
        else if not (proving ()) andalso last_before i = Word "theory" then link "type" "../../MKTDS/outline.html" w
        else if proving () andalso outermost () andalso w = "proof" then (begin_proof (); link "keyword" (page w) w)
        else if proving () andalso w = "qed" then (closing := true; scopes := [[]]; link "keyword" (page w) w)
        else if is_step i then name i w
        else if proving () andalso outermost () andalso not (isSome (named w)) andalso member (naming_words @ block_words) w then
          (naming := member naming_words w; scopes := [[]]; link "keyword" (page w) w)
        else if proving () andalso outermost () andalso (!naming orelse next i = Sign ":" andalso !binding = "") then name i w
        else
          case (last_before i, found cited w) of
              (Sign "=", SOME _) => if outermost () then link "keyword" (page w) w else term i w
            | (Sign "=", NONE) =>
                (case found rules w of SOME href => if outermost () andalso not (isSome (named w)) then link "type" href w else term i w | NONE => term i w)
            | (Word c, _) =>
                (case found cited c of
                     SOME prefix => if proving () then link "type" ("@" ^ prefix ^ w) w
                                    else if begins_line (beside ~1 (i - 1)) then span "name" [] w else term i w
                   | NONE => term i w)
            | _ => term i w
      and term i w =
        if !conditional <> "" andalso isSome (found conditions w) then
          (conditional := (if w = "free" andalso next i = Word "for" then "FreeFor" else valOf (found conditions w)); link "keyword" ("@" ^ !conditional) w)
        else if !conditional <> "" andalso w = "in" then link "keyword" ("@" ^ !conditional) w
        else if !binding <> "" andalso w = "in" then (binding := ""; link "keyword" "@membership" w)
        else if !binding <> "" andalso w = "set" then link "keyword" "@forall_sets" w
        else if !binding <> "" andalso is_variable w then (bind w i; span "bound" [htAttr "id" (variable_id i)] w)
        else
          case found symbols w of
              SOME entry => (if entry = "forall" orelse entry = "exists" then binding := w else (); link "keyword" ("@" ^ entry) w)
            | NONE =>
                case binder w of
                    SOME k => link "bound" ("#" ^ variable_id k) w
                  | NONE =>
                case named w of
                    SOME k => link (if is_variable w then "bound" else "") ("#" ^ variable_id k) w
                  | NONE => if w = "_" then link "mark" (page "left-out") w
                            else if is_metavariable w then link "bound" (glossary "metavariable") w
                            else if is_variable w then
                              (* x in { x | ... } *)
                              if before_ i = Sign "{" andalso next i = Sign "|" then (bind w i; span "bound" [htAttr "id" (variable_id i)] w)
                              else link "bound" (page "variable") w
                            else if CharVector.all Char.isDigit w then link "number" (page "number") w
                            else link "type" ("@" ^ w) w
      fun sign i s =
        let
          val shown =
            if s = "=" andalso is_step (beside ~1 (i - 1)) then link "mark" (page "step") s
            else if s = "/" andalso outermost () then span "mark" [] s
            else if member ["{", "}", "|"] s then link "mark" "@class_term" s
            else case found symbols s of
                     SOME entry => link "keyword" ("@" ^ entry) s
                   | NONE => (case found marks s of SOME entry => link "mark" (page entry) s | NONE => span "mark" [] s)
        in
          (if member ["(", "[", "{"] s then open_scope ()
           else if member [")", "]", "}"] s then close_scope ()
           else if s = "." then binding := "" else if s = ";" orelse s = ":" then scopes := [[]]
           (* in a list of formulas a quantifier ends at the comma, but `forall x, y` goes on *)
           else if s = "," andalso outermost () andalso !binding = "" andalso proving () then scopes := [[]] else ();
           if s <> "," then naming := false else ();
           if s = ";" andalso !closing then
             (closing := false; case !proofs of before_ :: rest => (names := before_; proofs := rest) | [] => ())
           else ());
          shown
        end
      fun one i =
        case at i of
            Space s => s
          | Word w => word i w
          | Text s => html_escape s
          | Comment s => span "comment" [] s
          | Sign s => sign i s
      (* [WHY] In the order of the text, because the scopes change on the way. *)
      fun go i = if i >= count then [] else let val shown = one i in shown :: go (i + 1) end
    in String.concat (go 0) end
end
end;
