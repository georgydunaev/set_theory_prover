(* program/zfct/site/ZFCT_html_generator.ML: the pages and data files of ZFCT, in the layout of
   shared/html/minimal_system_pages.ML (shared with NBGT and BASE). ZFCT has no kernel: every record is
   read from the theory file program/obt/zfct.obt, after program/obt/obt_checker.ML has accepted it.
   Run through zfct/site/export_ZFCT.ML: bash tools/export_site.sh --only ZFCT *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "obt/obt_checker.ML";

local
  open ObtChecker MinimalSystemPages
  val source = "program/obt/zfct.obt"
  val blocks =
    let val file = TextIO.openIn "obt/zfct.obt"
        val text = TextIO.inputAll file
    in TextIO.closeIn file; read text end

  (* [WHY] The pages say "checked", so a rejected block stops the export. *)
  val () = List.app (fn { block, part, problem, ... } : Verdict =>
    case problem of NONE => ()
      | SOME m => raise Fail (source ^ ", " ^ block ^ ", " ^ part ^ ": " ^ m)) (checkBlocks blocks)

  (* ---- formulas as text ---- *)

  fun commas xs = String.concatWith ", " xs
  fun application f args = if List.null args then f else f ^ "(" ^ commas args ^ ")"
  (* a formula or a proof, without outer parentheses *)
  fun shown_term t =
    case t of
        Var x => x
      | Meta (m, args) => application m (List.map shown_term args)
      | Par (m, args) => application m (List.map shown_term args)
      | Sym ("False", []) => s_bot
      | Sym ("Implies", [([], a), ([], b)]) => binary s_impl a b
      | Sym ("And", [([], a), ([], b)]) => binary s_and a b
      | Sym ("Or", [([], a), ([], b)]) => binary s_or a b
      | Sym ("Iff", [([], a), ([], b)]) => binary s_iff a b
      | Sym ("Not", [([], a)]) => s_neg ^ (if relation a then "(" ^ shown_term a ^ ")" else part a)
      | Sym ("In", [([], a), ([], b)]) => binary s_in a b
      | Sym ("Eq", [([], a), ([], b)]) => binary "=" a b
      | Sym ("Sub", [([], a), ([], b)]) => binary s_sub a b
      | Sym ("All", [([x], a)]) => g_for_all ^ x ^ ". " ^ scope a
      | Sym ("Ex", [([x], a)]) => s_exis ^ x ^ ". " ^ scope a
      | Sym ("AllIn", [([], b), ([x], a)]) => g_for_all ^ x ^ " " ^ s_in ^ " " ^ part b ^ ". " ^ scope a
      | Sym ("ExIn", [([], b), ([x], a)]) => s_exis ^ x ^ " " ^ s_in ^ " " ^ part b ^ ". " ^ scope a
      | Sym (f, args) =>
          (* (x. (P x)) is shown P, as the file may write it *)
          application f (List.map (fn (xs, Meta (m, ys)) => if not (List.null xs) andalso ys = List.map Var xs then m
                                                            else String.concat (List.map (fn x => x ^ ". ") xs) ^ shown_term (Meta (m, ys))
                                    | (xs, a) => String.concat (List.map (fn x => x ^ ". ") xs) ^ shown_term a) args)
  and binary sign a b = part a ^ " " ^ sign ^ " " ^ part b
  and relation (Sym (f, _)) = List.exists (fn g => g = f) ["In", "Eq", "Sub"]
    | relation _ = false
  and connective (Sym (f, _)) = List.exists (fn g => g = f) ["Implies", "And", "Or", "Iff"]
    | connective _ = false
  and quantified (Sym (f, _)) = List.exists (fn g => g = f) ["All", "Ex", "AllIn", "ExIn"]
    | quantified _ = false
  (* inside a connective, and behind a quantifier *)
  and part a = if connective a orelse quantified a then "(" ^ shown_term a ^ ")" else shown_term a
  and scope a = if connective a then "(" ^ shown_term a ^ ")" else shown_term a

  fun typing t a = t ^ " : " ^ shown_term a
  fun premise ({ name, params, ty } : Premise) = typing (application name (List.map (fn (x, a) => typing x a) params)) ty
  fun rule_text ({ premises, subject, ty, ... } : Rule) =
    (if List.null premises then "" else commas (List.map premise premises) ^ " " ^ s_derives ^ " ") ^
    typing (shown_term subject) ty

  (* ---- records ---- *)

  (* (block, section, rule) for every rule of the file *)
  val rules = List.concat (List.map
    (fn TypeBlock (b, sections) => List.concat (List.map (fn (s, rs) => List.map (fn r => (b, s, r)) rs) sections)
      | _ => []) blocks)
  fun is_definition (_, _, { other, ... } : Rule) = Option.isSome other
  fun defined f = List.exists (fn r => is_definition r andalso about (#3 r) = f) rules
  (* (P : Prop) |- P : type; it has no symbol of its own *)
  fun is_sort_rule (_, _, { subject = Meta _, ... } : Rule) = true
    | is_sort_rule _ = false
  fun is_symbol (r as (_, s, rule)) = s = "Formation" andalso not (is_sort_rule r) andalso not (defined (about rule))
  fun is_logic (r as (_, s, _)) = is_sort_rule r orelse s = "Introduction" orelse s = "Elimination"

  val in_file = ("Source", theory_file_link from_record nameZFCT source)
  val assumed = ("Status", "Assumed. The checker of theory files accepted it as well formed when this page was generated.")

  fun symbol_record (_, _, rule as { subject, ... } : Rule) num =
    {kind = "Symb", folder = "symbols", badge = ("badge-def", "Primitive"), num = num, name = about rule,
     fields = [("Form", formula_cell (shown_term subject)), ("Formation rule", formula_cell (rule_text rule)), in_file],
     text = rule_text rule}
  fun definition_record (_, _, rule as { subject, other, ... } : Rule) num =
    let val (left, right) = (shown_term subject, shown_term (Option.valOf other)) in
      {kind = "Def", folder = "definitions", badge = ("badge-def", "Abbreviation"), num = num, name = about rule,
       fields = [("Abbreviation", formula_cell left), ("Stands for", formula_cell right), in_file],
       text = left ^ " := " ^ right}
    end
  fun logic_record (r as (b, s, rule)) num =
    {kind = "Rul", folder = "rules", badge = ("badge-def", "Rule of logic"), num = num,
     name = if is_sort_rule r then "formula_is_type" else about rule,
     fields = [("Rule", formula_cell (rule_text rule)), ("Section", html_escape (b ^ ", " ^ s)), assumed, in_file],
     text = rule_text rule}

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
  (* in the order of the file *)
  val logic_records = List.concat (List.map
    (fn TypeBlock (b, _) => List.map logic_record (List.filter (fn r as (b', _, _) => b' = b andalso is_logic r) rules)
      | b => if is_logic_axiom b then [logic_axiom_record b] else []) blocks)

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

  fun theorem_record (name, st) num =
    {kind = "Thm", folder = "theorems", badge = ("badge-theorem", "Theorem"), num = num, name = name,
     fields = [("Statement", formula_cell (shown_term st)),
               ("Check", "The checker of theory files, " ^ shown "program/obt/obt_checker.ML" ^
                         ", accepted the proof when this page was generated. ZFCT has no kernel."),
               in_file],
     text = shown_term st}
  val theorem_records = List.mapPartial
    (fn TheoremBlock (name, st, _) => SOME (theorem_record (name, st)) | _ => NONE) blocks

  val about =
    htP (nameZFCT ^ " is the set theory ZFC with the axiom of Tarski, in classical first-order logic with equality. " ^
         "Every variable stands for a set; there are no classes, constants or function symbols. Unlike " ^
         commas all_systems ^ " it has no kernel: it is given by its axioms.") ^
    htP ("The entries are read from the theory file " ^ theory_file_link from_index nameZFCT source ^ ", which states the logic in natural deduction. " ^
         "A rule is written with its premises before " ^ s_derives ^ "; p : A says that p is a proof of the formula A.")
in
  val _ = publish
    {system = nameZFCT, generator = "set_theory_prover/program/zfct/site/ZFCT_html_generator.ML",
     source = source, subtitle = "ZFC set theory with the axiom of Tarski", about = about, articles = ["syntax", "axioms", "model"],
     sections = [("Language", records_of 1 (List.map symbol_record (List.filter is_symbol rules))),
                 ("Abbreviations", records_of 2 (List.map definition_record (List.filter is_definition rules))),
                 ("Rules of logic", records_of 3 logic_records),
                 ("Axioms of ZFC with Tarski's axiom", records_of 4 axiom_records),
                 ("Theorems", records_of 5 theorem_records)]}
end;
