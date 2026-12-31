(* program/zfct/site/ZFCT_html_generator.ML: the pages and data files of ZFCT, in the layout of
   shared/html/minimal_system_pages.ML (shared with NBGT and BASE). ZFCT has no pedestal: every record is
   read from the theory file program/obt/zfct.obt, after program/obt/obt_type_checker.ML has accepted it.
   Run through zfct/site/export_ZFCT.ML: bash tools/export_site.sh --only ZFCT *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "obt/obt_type_checker.ML";
use "obt/site/type_theory_pages.ML";

local
  open ObtTypeChecker MinimalSystemPages
  val source = "program/obt/zfct.obt"
  val blocks =
    let val file = TextIO.openIn "obt/zfct.obt"
        val text = TextIO.inputAll file
    in TextIO.closeIn file; read text end

  (* [WHY] The pages say "checked", so a rejected block stops the export. *)
  val () = List.app (fn { block, part, problem, ... } : Verdict =>
    case problem of NONE => ()
      | SOME m => raise Fail (source ^ ", " ^ block ^ ", " ^ part ^ ": " ^ m)) (checkBlocks blocks)

  (* ---- formulas as text (Unicode for pages, ASCII of NOTATION.txt for ZFCT.zfct) ---- *)

  type signs = {bot : string, impl : string, and_ : string, or_ : string, iff : string,
                neg : string, neq : string option, notin : string option, in_ : string, sub : string, forall : string, exists : string,
                derives : string}
  val unicode_signs : signs =
    {bot = s_bot, impl = s_impl, and_ = s_and, or_ = s_or, iff = s_iff, neg = s_neg, neq = SOME s_neq, notin = SOME g_not_an_element_of,
     in_ = s_in, sub = s_sub, forall = g_for_all, exists = s_exis, derives = s_derives}
  val ascii_signs : signs =
    {bot = "Bot", impl = "-->", and_ = "/\\", or_ = "\\/", iff = "<-->", neg = "~", neq = NONE, notin = NONE,
     in_ = "in", sub = "c=", forall = "forall ", exists = "exists ", derives = "|-"}

  structure M = MarkedSigns

  fun commas xs = String.concatWith ", " xs
  (* On the pages a sign carries its ASCII form and leads to the entry of its symbol, and a variable to its declaration (marked_signs.ML);
     in ZFCT.zfct both are plain text. scope: see MarkedSigns. *)
  fun marked (sg : signs) = #bot sg = #bot unicode_signs
  fun clean x = hd (String.fields (fn c => c = #"%") x)
  fun sign_with sg (field : signs -> string) entry title =
    if marked sg then M.sign {unicode = String.concat (String.tokens Char.isSpace (field sg)), ascii = field ascii_signs, meaning = M.Entry entry, title = title}
    else field sg
  fun bind_in sg (scope : M.scope) x = if marked sg then M.bind scope x else (clean x, scope)
  fun use_in sg (scope : M.scope) x = if marked sg then M.use_of scope x else clean x
  fun judgement title (unicode, ascii) = M.sign {unicode = String.concat (String.tokens Char.isSpace unicode), ascii = ascii,
                                                 meaning = M.Page "glossary/math.html#judgement", title = title}

  (* a formula or a proof, without outer parentheses *)
  fun shown_term_with (sg : signs) (scope : M.scope) t =
    let
      val show = shown_term_with sg scope
      fun word f w = if marked sg then M.sign {unicode = w, ascii = w, meaning = M.Entry f, title = ""} else w
      val sign = sign_with sg
      fun application f shown_f args = if List.null args then shown_f else shown_f ^ word f "(" ^ commas args ^ word f ")"
      fun premise m args = use_in sg scope m ^ (if List.null args then "" else "(" ^ commas (List.map show args) ^ ")")
      fun binary sign a b = part a ^ " " ^ sign ^ " " ^ part b
      (* a relation inside a connective stands in parentheses, as in the outlines of MKTD1A, MKTD2 and MKTD3 (operator, 2026-12-26) *)
      and connected sign a b = operand a ^ " " ^ sign ^ " " ^ operand b
      and operand a = if relation a then "(" ^ show a ^ ")" else part a
      and relation (Sym ("Not", [([], Sym ("Eq", _))])) = Option.isSome (#neq sg)
        | relation (Sym ("Not", [([], Sym ("In", _))])) = Option.isSome (#notin sg)
        | relation (Sym (f, _)) = List.exists (fn g => g = f) ["In", "Eq", "Sub"]
        | relation _ = false
      and connective (Sym (f, _)) = List.exists (fn g => g = f) ["Implies", "And", "Or", "Iff"]
        | connective _ = false
      and quantified (Sym (f, _)) = List.exists (fn g => g = f) ["All", "Ex", "AllIn", "ExIn"]
        | quantified _ = false
      (* inside a connective, and behind a quantifier *)
      and part a = if connective a orelse quantified a then "(" ^ show a ^ ")" else show a
      and body scope a = let val s = shown_term_with sg scope a in if connective a then "(" ^ s ^ ")" else s end
      (* between: what stands between the variable and the body *)
      and binder opening x between a = let val (shown, inner) = bind_in sg scope x in opening ^ shown ^ between ^ ". " ^ body inner a end
      (* (x. (P x)) is shown P, as the file may write it *)
      fun argument (xs as _ :: _, a as Meta (m, ys)) = if ys = List.map Var xs then use_in sg scope m else under scope (xs, a)
        | argument (xs, a) = under scope (xs, a)
      and under scope ([], a) = shown_term_with sg scope a
        | under scope (x :: xs, a) = let val (shown, inner) = bind_in sg scope x in shown ^ ". " ^ under inner (xs, a) end
      (* a relation that is negated: one sign on the pages *)
      fun negated a (field : signs -> string option) ascii entry title b c =
        case field sg of
            SOME u => binary (M.sign {unicode = String.concat (String.tokens Char.isSpace u), ascii = ascii, meaning = M.Entry entry, title = title}) b c
          | NONE => sign #neg "Not" "not" ^ "(" ^ show a ^ ")"
    in
        case t of
            Var x => use_in sg scope x
          | Meta (m, args) => premise m args
          | Par (m, args) => premise m args
          | Sym ("False", []) => sign #bot "False" "falsity"
          | Sym ("Implies", [([], a), ([], b)]) => connected (sign #impl "Implies" "implies") a b
          | Sym ("And", [([], a), ([], b)]) => connected (sign #and_ "And" "and") a b
          | Sym ("Or", [([], a), ([], b)]) => connected (sign #or_ "Or" "or") a b
          | Sym ("Iff", [([], a), ([], b)]) => connected (sign #iff "Iff" "if and only if") a b
          | Sym ("Not", [([], a as Sym ("Eq", [([], b), ([], c)]))]) => negated a #neq "/=" "Eq" "is not equal to" b c
          | Sym ("Not", [([], a as Sym ("In", [([], b), ([], c)]))]) => negated a #notin "notin" "In" "is not an element of" b c
          | Sym ("Not", [([], a)]) => sign #neg "Not" "not" ^ (if relation a then "(" ^ show a ^ ")" else part a)
          | Sym ("In", [([], a), ([], b)]) => binary (sign #in_ "In" "is an element of") a b
          | Sym ("Eq", [([], a), ([], b)]) => binary (word "Eq" "=") a b
          | Sym ("Sub", [([], a), ([], b)]) => binary (sign #sub "Sub" "is a subset of") a b
          | Sym ("All", [([x], a)]) => binder (sign #forall "All" "for all") x "" a
          | Sym ("Ex", [([x], a)]) => binder (sign #exists "Ex" "there exists") x "" a
          | Sym ("AllIn", [([], b), ([x], a)]) => binder (sign #forall "AllIn" "for all elements") x (" " ^ sign #in_ "AllIn" "is an element of" ^ " " ^ part b) a
          | Sym ("ExIn", [([], b), ([x], a)]) => binder (sign #exists "ExIn" "there exists an element") x (" " ^ sign #in_ "ExIn" "is an element of" ^ " " ^ part b) a
          | Sym (f, args) => application f (word f f) (List.map argument args)
    end

  val shown_term = shown_term_with unicode_signs []
  val ascii_term = shown_term_with ascii_signs []

  fun typing_with sg scope t a =
    if marked sg then
      t ^ " " ^ judgement "has the type" (":", ":") ^ " " ^
      (case a of Sym ("type", []) => judgement "is a type" ("type", "type") | _ => shown_term_with sg scope a)
    else t ^ " : " ^ shown_term_with sg scope a
  (* things that are declared one after the other, each in the scope of those before it *)
  fun declared one scope items =
    let val (shown, scope) = List.foldl (fn (item, (shown, scope)) => let val (s, scope) = one scope item in (s :: shown, scope) end) ([], scope) items
    in (commas (List.rev shown), scope) end
  fun premise_with sg scope ({ name, params, ty } : Premise) =
    let
      fun param scope (x, a) = let val (shown, inner) = bind_in sg scope x in (typing_with sg scope shown a, inner) end
      val (shown_params, inner) = declared param scope params
      val (shown, after) = bind_in sg scope name
    in (typing_with sg inner (if List.null params then shown else shown ^ "(" ^ shown_params ^ ")") ty, after) end
  fun rule_text ({ premises, subject, ty, ... } : Rule) =
    let val (shown, scope) = declared (premise_with unicode_signs) [] premises in
      (if List.null premises then "" else shown ^ " " ^ judgement "follows from the premises before it" (s_derives, "|-") ^ " ") ^
      typing_with unicode_signs scope (shown_term_with unicode_signs scope subject) ty
    end

  (* ---- records ---- *)

  (* The blocks that declare a type are entries with their rules (obt/site/type_declarations.ML). [WHY] A block whose symbols stand for
     something else is no type of its own: its symbols are abbreviations, each an entry with its definition. *)
  fun is_definition ({ other, ... } : Rule) = Option.isSome other
  fun defines (_, sections) = List.exists (fn (_, rs) => List.exists is_definition rs) (sections : (string * Rule list) list)
  val type_blocks = List.mapPartial (fn TypeBlock b => SOME b | _ => NONE) blocks
  val types = List.filter (not o defines) type_blocks
  val definitions = List.concat (List.map (fn (_, sections) => List.filter is_definition (List.concat (List.map #2 sections))) type_blocks)
  val notation : TypeTheoryPages.notation =
    {term = shown_term_with unicode_signs, operand = shown_term_with unicode_signs, definition = fn (_, _, body) => shown_term body}
  val written = TypeDeclarations.read ["Type"] (theory_file_text "obt/zfct.obt")
  val declarations = List.map (fn (b, sections) =>
    case List.find (fn (_, name, _) => name = b) written of
        SOME (_, _, w) => (b, TypeTheoryPages.declaration notation (b, sections, w))
      | NONE => raise Fail (source ^ ": the block " ^ b ^ " does not begin a line")) types
  fun parts_of name = case List.find (fn (b, _) => b = name) declarations of SOME (_, (_, parts)) => parts | NONE => []
  (* a symbol -> the type and the rule that introduce it *)
  val introduced = List.concat (List.map (fn (b, sections) => List.concat (List.map (fn (s, rs) =>
    List.mapPartial (fn (n, { subject = Sym (f, _), ... } : Rule) => SOME (f, (b, n)) | _ => NONE)
      (ListPair.zip (TypeDeclarations.names (b, s, rs), rs))) sections)) types)
  fun introduced_by f = Option.map #2 (List.find (fn (g, _) => g = f) introduced)

  val in_file = ("Source", theory_file_link from_record nameZFCT source)
  val assumed = ("Status", "Assumed. The type checker of theory files accepted it as well formed when this page was generated.")

  fun type_record (b, (parameters, _)) num =
    {kind = type_declaration, folder = "types", badge = ("badge-def", "Type declaration"), num = num, name = b,
     fields = (if parameters = "" then [] else [("Parameters", formula_cell parameters)]) @ [assumed, in_file], text = parameters}
  fun definition_record (rule as { subject, other, ... } : Rule) num =
    let val (left, right) = (shown_term subject, shown_term (Option.valOf other)) in
      {kind = "Def", folder = "definitions", badge = ("badge-def", "Abbreviation"), num = num, name = about rule,
       fields = [("Abbreviation", formula_cell left), ("Stands for", formula_cell right), in_file],
       text = left ^ " " ^ M.sign {unicode = ":=", ascii = ":=", meaning = M.Page "glossary/math.html#definition", title = "stands for"} ^ " " ^ right}
    end
  (* an axiom with parameters is cited with all of them, as a rule whose subject is its name *)
  fun axiom_rule (name, premises, st) =
    { premises = premises, other = NONE, ty = st,
      subject = Sym (name, List.map (fn { name = p, params, ... } : Premise =>
        (List.map #1 params, Meta (p, List.map (Var o #1) params))) premises) }
  (* [WHY] classical is a rule of the logic, not an axiom of set theory: it is listed with the rules of logic *)
  val logic_axioms = ["classical"]
  fun is_logic_axiom (AxiomBlock (name, _, _)) = List.exists (fn a => a = name) logic_axioms
    | is_logic_axiom _ = false
  fun logic_axiom_record (AxiomBlock (a as (name, _, _))) num =
        let val rule = axiom_rule a in
          {kind = "Rul", folder = "rules", badge = ("badge-def", "Rule of logic"), num = num, name = name,
           fields = [("Rule", formula_cell (rule_text rule)), assumed, in_file], text = rule_text rule}
        end
    | logic_axiom_record _ _ = raise Fail "ZFCT generator: a rule of logic is an Axm block"
  val logic_records = List.mapPartial (fn b => if is_logic_axiom b then SOME (logic_axiom_record b) else NONE) blocks

  fun meaning name =
    case name of
        "extensionality" => "sets with the same elements are equal"
      | "foundation" => "a nonempty set has an element disjoint from it"
      | "pairing" => "two sets are elements of some set"
      | "union" => "the elements of the elements of a set are in some set"
      | "power_set" => "the subsets of a set are elements of some set"
      | "infinity" => "some set contains the empty set and, with each element, its successor"
      | "separation" => "the elements of a set that satisfy a formula form a set; one axiom for every formula P"
      | "replacement" => "the values of a function given by a formula, on the elements of a set, are in some set; one axiom for every formula P"
      | "choice" => "for a set of disjoint nonempty sets some set has exactly one element in common with each of them"
      | "tarski" => "every set is an element of a universe"
      | _ => raise Fail ("ZFCT generator: no meaning of " ^ name)
  fun axiom_record badge name text num =
    {kind = "Axm", folder = "axioms", badge = ("badge-axiom", badge), num = num, name = name,
     fields = [("Meaning", html_escape (meaning name)), ("Statement", formula_cell text), assumed, in_file], text = text}
  val axiom_records = List.concat (List.map
    (fn b as AxiomBlock (name, [], st) => if is_logic_axiom b then [] else [axiom_record "Axiom" name (shown_term st)]
      | b as AxiomBlock (a as (name, _, _)) =>
          if is_logic_axiom b then [] else [axiom_record "Axiom schema" name (rule_text (axiom_rule a))]
      | _ => []) blocks)

  val used_axioms = ObtLabels.axiomsUsed (fn name => not (List.exists (fn a => a = name) logic_axioms)) blocks
  fun theorem_record (name, st) num =
    {kind = "Thm", folder = "theorems", badge = ("badge-theorem", "Theorem"), num = num, name = name,
     fields = [("Statement", formula_cell (shown_term st)),
               ("Check", "The type checker of theory files, " ^ shown "program/obt/obt_type_checker.ML" ^
                         ", accepted the proof when this page was generated. ZFCT has no pedestal."),
               axioms_used (used_axioms name),
               in_file],
     text = shown_term st}
  val theorem_records = List.mapPartial
    (fn TheoremBlock (name, st, _) => SOME (theorem_record (name, st)) | _ => NONE) blocks

  (* [WHY] ZFCT.zfct (#8481, decision mktd3/outline-downloads): the abbreviations, axioms and theorem
     statements of program/obt/zfct.obt in the ASCII notation of NOTATION.txt, headed "theory ZFCT;"
     (statements only, no proofs; ZFCT has no pedestal). *)
  val zfct_source =
    let
      val defs = List.map
        (fn ({ subject, other, ... } : Rule) =>
           "abbrev " ^ ascii_term subject ^ " := " ^ ascii_term (Option.valOf other) ^ ";")
        definitions
      val axms = List.concat (List.map
        (fn b as AxiomBlock (name, [], st) =>
              if is_logic_axiom b then [] else ["axiom " ^ name ^ " : " ^ ascii_term st ^ ";"]
          | b as AxiomBlock (name, prems, st) =>
              if is_logic_axiom b then []
              else ["axiom " ^ name ^
                    String.concat (List.map (fn p => " (" ^ #1 (premise_with ascii_signs [] p) ^ ")") prems) ^
                    " : " ^ ascii_term st ^ ";"]
          | _ => []) blocks)
      val thms = List.mapPartial
        (fn TheoremBlock (name, st, _) => SOME ("theorem " ^ name ^ " : " ^ ascii_term st ^ ";")
          | _ => NONE) blocks
      val text = String.concatWith "\n"
        (["theory ZFCT;",
          "# ZFCT: ZFC set theory with Tarski's axiom of universes (generated from " ^ source ^ ").",
          "# Statements only, in the ASCII notation of NOTATION.txt; ZFCT has no pedestal.",
          "",
          "section \"Abbreviations\";"] @ defs @
         ["",
          "section \"Axioms of ZFC with Tarski's axiom\";"] @ axms @
         ["",
          "section \"Theorems\";"] @ thms @ [""])
      val () = if List.all (fn c => Char.ord c < 128) (String.explode text) then ()
               else raise Fail "ZFCT.zfct: non-ASCII character in generated source"
    in text end

  val about =
    htP (nameZFCT ^ " is the set theory ZFC with the axiom of Tarski, in classical first-order logic with equality. " ^
         "Every variable stands for a set; there are no classes, constants or function symbols. Unlike " ^
         commas all_systems ^ " it has no pedestal: it is given by its axioms.") ^
    htP ("The entries are read from the theory file " ^ theory_file_link from_index nameZFCT source ^ ", which states the logic in natural deduction. " ^
         "A rule is written with its premises before " ^ s_derives ^ "; p : A says that p is a proof of the formula A.")
in
  val _ = publish_with
    {labels = #labels no_extras, levels = #levels no_extras, theory_file = #theory_file no_extras, below = #below no_extras,
     json = #json no_extras, also_in = #also_in no_extras, entry_of = Option.map #2 o introduced_by, entries = #entries no_extras,
     signs = #signs no_extras, remarks = #remarks no_extras, parts = parts_of}
    {system = nameZFCT, generator = "set_theory_prover/program/zfct/site/ZFCT_html_generator.ML",
     source = source, source_text = SOME zfct_source,
     subtitle = "ZFC set theory with the axiom of Tarski", about = about, articles = ["syntax", "axioms", "model"],
     (* a proof names the symbol of a rule; the page of its type lists the proof *)
     citations = List.map (fn (user, cited) => (user, List.map (fn n => case introduced_by n of SOME (b, _) => b | NONE => n) cited))
                   (ObtLabels.citations blocks),
     sections = [("Types", records_of 1 (List.map type_record declarations)),
                 ("Abbreviations", records_of 2 (List.map definition_record definitions)),
                 ("Rule of classical logic", records_of 3 logic_records),
                 ("Axioms of ZFC with Tarski's axiom", records_of 4 axiom_records),
                 ("Theorems", records_of 5 theorem_records)]}
end;
