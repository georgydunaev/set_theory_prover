(* program/zfct/site/ZFCT_html_generator.ML: the pages and data files of ZFCT, in the layout of
   shared/html/minimal_system_pages.ML (shared with NBGT and BASE). ZFCT has no pedestal: every record is
   read from the theory file program/obt/zfct.obt, after program/obt/obt_type_checker.ML has accepted it.
   Run through zfct/site/export_ZFCT.ML: bash tools/export_site.sh --only ZFCT *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "obt/obt_type_checker.ML";
use "obt/site/type_theory_pages.ML";
use "zfct/site/zfct_notation.ML";

local
  open ObtTypeChecker MinimalSystemPages ZFCTNotation
  structure M = MarkedSigns
  val source = "program/obt/zfct.obt"
  val blocks =
    let val file = TextIO.openIn "obt/zfct.obt"
        val text = TextIO.inputAll file
    in TextIO.closeIn file; read text end

  (* [WHY] The pages say "checked", so a rejected block stops the export. *)
  val () = List.app (fn { block, part, problem, ... } : Verdict =>
    case problem of NONE => ()
      | SOME m => raise Fail (source ^ ", " ^ block ^ ", " ^ part ^ ": " ^ m)) (checkBlocks blocks)

  (* ---- records ---- *)

  (* The blocks that declare a type are entries with their rules (obt/site/type_declarations.ML). [WHY] A block whose symbols stand for
     something else is no type of its own: its symbols are abbreviations, each an entry with its definition. *)
  fun is_definition ({ other, ... } : Rule) = Option.isSome other
  fun defines (_, sections) = List.exists (fn (_, rs) => List.exists is_definition rs) (sections : (string * Rule list) list)
  val type_blocks = List.mapPartial (fn TypeBlock b => SOME b | _ => NONE) blocks
  val types = List.filter (not o defines) type_blocks
  val definitions = List.concat (List.map (fn (_, sections) => List.filter is_definition (List.concat (List.map #2 sections))) type_blocks)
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
