(* program/obt/site/mktd3_pages.ML: the pages and data files of MKTD3, printed by type_theory_pages.ML from MKTD3.obt, the theory file
   that stage 1 writes from the .mktd3 files (decision mktd3/two-stages). This file says how MKTD3 writes its terms, and which of its
   entries are definitions and postulates. It does not load the pedestal: everything on the pages is read from the theory file, after
   program/obt/obt_type_checker.ML has accepted it.

   The notation is that of the MKTD2 pages, which are printed from the terms of the pedestal (mktd3/site/formula_signs.ML).
   Loaded by mktd3/site/export_MKTD3.ML, after html_common.ML, minimal_system_pages.ML and obt_type_checker.ML. *)

use "obt/site/type_theory_pages.ML";

structure MKTD3Pages =
struct
local
  open ObtTypeChecker
  structure M = MarkedSigns

  (* a sign that a rule or a definition explains *)
  fun sign entry title (unicode, ascii) = M.sign {unicode = unicode, ascii = ascii, meaning = M.Entry entry, title = title}
  fun word entry title w = sign entry title (w, w)

  (* symbols that are printed c(a) under another name than their own: the Unicode and the ASCII form *)
  fun spelling c =
    case c of
        "Power" => (g_math_script_cap_p, "Power") | "Union" => (g_n_ary_union, "Union") | "Inter" => (g_n_ary_intersection, "Inter")
      | "DunaevPr1" => ("pr1", "pr1") | "DunaevPr2" => ("pr2", "pr2") | "Mark" => ("mark", "mark")
      | "EmptySet" => (g_empty_set, "EmptySet") | "omega" => (g_greek_small_omega, "omega")
      | "False" => (g_math_double_struck_digit_zero, "False") | "True" => (g_math_double_struck_digit_one, "True")
      | "prop" => ("Prop", "Prop") | _ => (c, c)
  (* symbols that stand between their two arguments *)
  fun infix_sign c =
    case c of
        "Subclass" => SOME ("is a subclass of", (g_subset_of_or_equal_to, "c=")) | "BinUnion" => SOME ("union", (g_union, "u+"))
      | "BinInter" => SOME ("intersection", (g_intersection, "n*"))
      | "CardLessEq" => SOME ("has at most as many elements as", (g_precedes_or_equal_to, "<="))
      | "CardLess" => SOME ("has fewer elements than", (g_precedes, "<"))
      | "In" => SOME ("is an element of", (g_element_of, "in")) | _ => NONE

  (* The operations of the libraries (texts/), whose first argument is the structure: the sign, what it says and the forms.
     [WHY] The sign leaves the structure out, as mathematics does; the tooltip of the sign names it, and its link leads to the operation.
     \Scaling is a dot here and may be a space in a theory file: decision mktd3/scaling. *)
  val dot = (g_dot_operator, "\\Scaling")
  fun structure_sign c =
    case c of
        "scaled" => SOME ("a number times a vector of", dot) | "smul" => SOME ("a number times a vector of", dot)
      | "gadd" => SOME ("sum in", ("+", "+")) | "radd" => SOME ("sum in", ("+", "+"))
      | "gneg" => SOME ("the negative in", ("-", "-")) | "rneg" => SOME ("the negative in", ("-", "-"))
      | "rsub" => SOME ("difference in", ("-", "-")) | "nsub" => SOME ("difference in", ("-", "-"))
      | "rmul" => SOME ("product in", ("*", "*")) | "rtimes" => SOME ("product of real numbers of", ("*", "*"))
      | "ctimes" => SOME ("product of complex numbers of", ("*", "*"))
      | "fle" => SOME ("less than or equal in", (g_less_than_or_equal_to, "<=")) | "le" => SOME ("less than or equal in the real numbers of", (g_less_than_or_equal_to, "<="))
      | "flt" => SOME ("less than in", ("<", "<"))
      | "norm" => SOME ("norm in", ("|", "|")) | "fabs" => SOME ("absolute value in", ("|", "|"))
      | "gzero" => SOME ("the zero of", ("0", "0")) | "rzero" => SOME ("the zero of", ("0", "0")) | "rone" => SOME ("the one of", ("1", "1"))
      | _ => NONE
  (* the arguments behind the structure; nsub K E x y has the field before the space *)
  fun operands ("nsub", _ :: ([], e) :: rest) = SOME (e, rest)
    | operands (_, ([], g) :: rest) = SOME (g, rest)
    | operands _ = NONE

  fun numeral (Sym ("0", [])) : IntInf.int option = SOME 0
    | numeral (Sym ("succ", [([], n)])) = Option.map (fn k => k + 1) (numeral n)
    | numeral _ = NONE

  (* the types and propositions with a binder *)
  fun quantifier (Sym (f, [([], a), ([x], b)])) =
        if List.exists (fn g => g = f) ["Forall", "Pi", "Exists", "And", "Sigma"] then SOME (f, x, a, b) else NONE
    | quantifier _ = NONE
  (* [WHY] A binder that is named _ in the file is no binder for the reader: A -> B, A * B. *)
  fun is_quantified t = case quantifier t of SOME (_, x, _, _) => x <> "_" | NONE => false

  val binders = ref 0
  (* scope: the variables in scope, the innermost first, with the numbers of their binders *)
  type scope = (string * int) list

  fun name_of x = DisplayedNames.mark x
  fun variable meaning x = M.sign {unicode = name_of x, ascii = x, meaning = meaning, title = ""}
  fun commas xs = String.concatWith ", " xs

  fun term_in (scope : scope) t : string =
    let
      val sub = term_in scope
      fun quantified a = if is_quantified a then "(" ^ sub a ^ ")" else sub a
      fun infix_of a sign b = "(" ^ a ^ " " ^ sign ^ " " ^ b ^ ")"
      fun bind (scope : scope) x = let val n = !binders in binders := n + 1; (variable (M.Declared n) x, (x, n) :: scope) end
      (* opening, the variable x, closing, and the body, in which x is bound *)
      fun binder opening x closing body = let val (shown, inner) = bind scope x in opening ^ shown ^ closing ^ term_in inner body end
      (* (x. (B x)) is shown B, as the file may write it *)
      fun argument (xs, Meta (m, ys)) =
            if not (null xs) andalso ys = List.map Var xs then sub (Meta (m, [])) else under xs (Meta (m, ys))
        | argument (xs, a) = under xs a
      and under [] a = sub a
        | under xs a =
            let val (shown, inner) = List.foldl (fn (x, (shown, scope)) => let val (s, scope) = bind scope x in (shown ^ s ^ ". ", scope) end)
                                       ("", scope) xs
            in shown ^ term_in inner a end
      fun applied c [] = sign c "" (spelling c)
        | applied c args = sign c "" (spelling c) ^ word c "" "(" ^ commas (List.map argument args) ^ word c "" ")"
      fun premise_name m = case List.find (fn (y, _) => y = m) scope of SOME (_, n) => variable (M.Bound n) m | NONE => name_of m
      fun premise m [] = premise_name m
        | premise m args = premise_name m ^ "(" ^ commas (List.map sub args) ^ ")"
      (* the quantifier is bounded when the first premise or part says that the variable is an element of a class *)
      fun guarded x (Sym ("In", [([], Var u), ([], domain)])) = if u = x andalso not (occurs x domain) then SOME domain else NONE
        | guarded _ _ = NONE
      fun bounded opening x domain b = binder (opening ^ "(") x (sign "In" "is an element of" (g_element_of, " in ") ^ sub domain ^ ")(") b ^ ")"
      val for_all = sign "Forall" "for all" (g_for_all, "forall")
      val there_exists = sign "Exists" "there exists" (g_there_exists, "exists")
      fun shown_quantifier (f, x, a, b) =
        if x = "_" then
          (if f = "Forall" orelse f = "Pi"
           then infix_of (quantified a) (sign f "function type; for propositions, implies" (g_rightwards_arrow, "->")) (sub b)
           else infix_of (quantified a) (sign f "both, a pair" (g_multiplication_sign, "*")) (quantified b))
        else
          let
            val class = a = Sym ("Class", [])
            fun typed opening after b = binder (opening ^ "(") x (":" ^ sub a ^ after) b
          in
            case (f, quantifier b) of
                ("Forall", SOME ("Forall", "_", guard, rest)) =>
                  (case if class then guarded x guard else NONE of
                       SOME domain => bounded for_all x domain rest
                     | NONE => typed (sign f "dependent product" (g_greek_cap_pi, "Pi")) "), " b)
              | ("Exists", SOME ("And", "_", guard, rest)) =>
                  (case if class then guarded x guard else NONE of
                       SOME domain => bounded there_exists x domain rest
                     | NONE => typed there_exists ")(" b ^ ")")
              | ("Exists", _) => typed there_exists ")(" b ^ ")"
              | _ => if f = "Forall" orelse f = "Pi" then typed (sign f "dependent product" (g_greek_cap_pi, "Pi")) "), " b
                     else typed (sign f "dependent sum" (g_greek_cap_sigma, "Sigma")) "), " b
          end
    in
      case numeral t of
          SOME n => word "Nat" "" (IntInf.toString n)
        | NONE =>
      case quantifier t of
          SOME q => shown_quantifier q
        | NONE =>
      case t of
          Var x => (case List.find (fn (y, _) => y = x) scope of SOME (_, n) => variable (M.Bound n) x | NONE => variable M.Plain x)
        | Meta (m, args) => premise m args
        | Par (m, args) => premise m args
        | Sym ("fn", [([], a), ([x], b)]) =>
            "(" ^ binder (sign "fn" "function" (g_greek_small_lamda, "fun ") ^ "(") x (":" ^ sub a ^ "). ") b ^ ")"
        | Sym ("app", [([], f), ([], a)]) => word "app" "" "(" ^ sub f ^ " " ^ sub a ^ word "app" "" ")"
        | Sym ("pair", [_, ([], a), ([], b)]) =>
            let val bracket = sign "pair" "a pair" in
              bracket (g_math_left_angle_bracket, "<") ^ sub a ^ ", " ^ sub b ^ bracket (g_math_right_angle_bracket, ">") end
        | Sym ("Id", [_, ([], a), ([], b)]) => infix_of (sub a) (word "Id" "equality" "=") (sub b)
        | Sym ("Iff", [([], a), ([], b)]) =>
            infix_of (quantified a) (sign "Iff" "if and only if" (#unicode (#iffTy v2TypeSymbols), #ascii (#iffTy v2TypeSymbols))) (quantified b)
        | Sym ("Or", [([], a), ([], b)]) =>
            infix_of (quantified a) (sign "Or" "or" (#unicode (#disj v1FormulaSymbols), #ascii (#disj v1FormulaSymbols))) (quantified b)
        | Sym ("Singleton", [([], a)]) =>
            let val brace = word "Singleton" "the set with one element" in brace "{" ^ sub a ^ brace "}" end
        | Sym ("UPair", [([], a), ([], b)]) =>
            let val brace = word "UPair" "unordered pair" in brace "{" ^ sub a ^ ", " ^ sub b ^ brace "}" end
        | Sym ("pr", [([], s), ([], l)]) => applied "pr" [([], s)] ^ word "pr" "" "(" ^ sub l ^ word "pr" "" ")"
        | Sym ("ClassMap", [([], f), ([], a), ([], b)]) =>
            let val sign = sign "ClassMap" "is a function from one class to another"
            in "(" ^ sub f ^ " " ^ sign (":", ":") ^ " " ^ sub a ^ " " ^ sign (g_rightwards_arrow, "->") ^ " " ^ sub b ^ ")" end
        | Sym (c, args) =>
      case (structure_sign c, operands (c, args)) of
          (SOME (meaning, forms), SOME (g, rest)) =>
            let val shown = sign c (html_escape (meaning ^ " " ^ M.plain (sub g))) forms
            in case rest of
                   [] => if List.exists (fn z => z = c) ["gzero", "rzero", "rone"] then shown else applied c args
                 | [([], a)] => if c = "norm" orelse c = "fabs" then shown ^ sub a ^ shown
                                else if c = "gneg" orelse c = "rneg" then "(" ^ shown ^ sub a ^ ")" else applied c args
                 | [([], a), ([], b)] => infix_of (sub a) shown (sub b)
                 | _ => applied c args end
        | _ =>
      case t of
          Sym (c, [([], n)]) =>
            if c = "LargeType" orelse c = "SmallType"
            then (case numeral n of SOME k => word c "" (c ^ "_" ^ IntInf.toString k) | NONE => word c "" (c ^ "_") ^ sub n) else applied c [([], n)]
        | Sym (c, args as [([], a), ([], b)]) =>
            (case infix_sign c of SOME (title, forms) => infix_of (sub a) (sign c title forms) (sub b) | NONE => applied c args)
        | Sym (c, args) => applied c args
        | _ => raise Fail "mktd3_pages.ML: a variable or a premise is printed above"
    end
  val term = term_in []

  fun definition (name, premises : Premise list, body) =
    (* [WHY] The definition of a sign shows its name, or it would read x + y := x + y. *)
    (if Option.isSome (structure_sign name)
     then word name "" name ^ "(" ^ commas (List.map (fn { name = p, ... } : Premise => term (Meta (p, []))) premises) ^ ")"
     else term (Sym (name, List.map (fn { name = p, params, ... } => (List.map #1 params, Meta (p, List.map (Var o #1) params))) premises))) ^
    " := " ^ term body

  (* The records of the pedestal that characterise a symbol are called def_..., the assumptions that are no axioms of class theory pst_... *)
  fun kind_of name =
    if String.isPrefix "def_" name then SOME ("Def", "definitions", ("badge-def", "Definition, with a proof"))
    else if String.isPrefix "pst_" name then SOME ("Pst", "postulates", ("badge-axiom", "Postulate"))
    else NONE

  (* #8114: the one axiom list of MKTD1A and MKTD3 on the site. [WHY] The tables are those of verified_theorems.ML, which this program does not
     load; the report repeats them, and the gate compares it with them (step 5e). *)
  val footprint = "docs/generated/" ^ nameMKTD3 ^ "_AXIOM_FOOTPRINT.txt"
  fun axiom_tables () =
    let
      val file = TextIO.openIn ("../" ^ footprint)
      val lines = String.fields (fn c => c = #"\n") (TextIO.inputAll file) before TextIO.closeIn file
      fun from [] = raise Fail (footprint ^ " has no table of axioms")
        | from (l :: rest) = if String.isPrefix "Class-theory axioms postulated" l then l :: rest else from rest
      fun until [] = [] | until (l :: rest) = if String.isPrefix "Postulates used by" l then [] else l :: until rest
    in htSectionA [htAttr "id" "axiom-table"]
         (htH2 ("The axioms of " ^ nameMKTD1A ^ " and " ^ nameMKTD3) ^
          htP ("From the report " ^ htCode footprint ^ ". " ^ htCode "theorem" ^ " is the kind of a theorem of " ^ nameMKTD1A ^ " that " ^
               nameMKTD3 ^ " assumes until it is derived there.") ^
          htPre (html_escape (String.concatWith "\n" (until (from lines))))) end
in
  val notation : TypeTheoryPages.notation = { term = term, operand = term, definition = definition }

  (* stage1: the folder in which tools/mktd3_library_to_obt.py --write has written MKTD3.obt and MKTD3.mktd3 *)
  fun publish stage1 =
    let
      val path = stage1 ^ "/" ^ outline_theory_file nameMKTD3
      val file = TextIO.openIn (stage1 ^ "/" ^ outline_source_file nameMKTD3)
      val source_text = TextIO.inputAll file before TextIO.closeIn file
      val lines = String.fields (fn c => c = #"\n") (theory_file_text path)
      fun blocks_of word = List.mapPartial (fn line => case String.tokens Char.isSpace line of
        w :: name :: _ => if w = word andalso String.isPrefix word line then SOME name else NONE | _ => NONE) lines
      val type_blocks = blocks_of "Type"
      fun is_type block = List.exists (fn t => t = block) type_blocks
      val () = List.app remove_generated retired_outputs
    in
      TypeTheoryPages.publish_file
        {system = nameMKTD3, source = "generated/" ^ outline_theory_file nameMKTD3, path = path, source_text = SOME source_text,
         generator = "set_theory_prover/program/obt/site/mktd3_pages.ML", subtitle = "class theory as a dependent type theory",
         articles = ["syntax", "file_syntax", "rules", "model"],
         title = fn block => if is_type block then "Types" else "Symbols, abbreviations and axioms",
         axioms = blocks_of "Axm", operations = [], notation = notation, headings = true, kind_of = kind_of, entries = "library.html",
         about = htP (nameMKTD3 ^ " is class theory with global choice, Tarski's axiom of universes and Dunaev pairs, written as a dependent type theory. " ^
                      "Its pedestal checks the library, which is written in .mktd3 files, and writes it as the theory file " ^ outline_theory_file nameMKTD3 ^
                      ". The type checker of theory files checks that file by its rules, without the pedestal, and these pages show what it accepted. " ^
                      "An entry shows which system checked it and which axioms its proof uses. " ^
                      htAA [htAttr "href" "symbols/index.html"] "The symbols of the pedestal" ^ " have pages of their own.") ^
                 axiom_tables ()}
    end
end
end;
