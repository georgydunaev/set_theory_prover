(* program/obt/site/type_theory_pages.ML: the pages and data files of a theory file: of MKTD3 (mktd3_pages.ML), and of a type theory without a pedestal
   (ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE) or of Metamath, in the layout of shared/html/minimal_system_pages.ML. Every record is read from the theory
   file after program/obt/obt_type_checker.ML has accepted it: one section for each Type block of the file, one
   record for each rule and each Axm block, the definitions (Const and abbreviations), and the theorems
   (Thm and Schema) with their proofs.
   Loaded by the generators of these systems, after html_common.ML,
   minimal_system_pages.ML and obt_type_checker.ML. *)

use "obt/obt_labels.ML";

structure TypeTheoryPages =
struct
local
  open ObtTypeChecker MinimalSystemPages

  fun commas xs = String.concatWith ", " xs
  (* a variable or a premise. [WHY] a binder that the type checker opened has a % in its name *)
  fun shown_name x = DisplayedNames.mark (hd (String.fields (fn c => c = #"%") x))

  fun numeral (Sym ("0", [])) : IntInf.int option = SOME 0
    | numeral (Sym ("succ", [([], n)])) = Option.map (fn k => k + 1) (numeral n)
    | numeral _ = NONE

  (* [WHY] The symbols of logic and of class theory are shown with their signs, as in the outlines of the other systems.
     The names are those of the theory files; a symbol with another number of arguments, such as Eq of a type theory, is
     shown as an application. *)
  fun infix_sign f =
    case f of
        "Implies" => SOME s_impl | "And" => SOME s_and | "Or" => SOME s_or | "Iff" => SOME s_iff
      | "In" => SOME s_in | "Eq" => SOME "=" | "Subclass" => SOME s_sub | _ => NONE
  (* a = b and a in b, negated, are written with one sign *)
  fun is_negated_relation (Sym ("Not", [([], Sym (f, [([], _), ([], _)]))])) = f = "Eq" orelse f = "In"
    | is_negated_relation _ = false
  fun is_infix (Sym (f, [([], _), ([], _)])) = isSome (infix_sign f)
    | is_infix t = is_negated_relation t
  fun is_quantified (Sym ("All", [([_], _)])) = true
    | is_quantified (Sym ("Ex", [([_], _)])) = true
    | is_quantified (Sym ("AllIn", [([], _), ([_], _)])) = true
    | is_quantified (Sym ("ExIn", [([], _), ([_], _)])) = true
    | is_quantified _ = false
  fun is_relation (t as Sym (f, _)) = is_negated_relation t orelse List.exists (fn g => g = f) ["In", "Eq", "Subclass"]
    | is_relation _ = false
  fun is_arrow (Sym ("Pi", [_, ([x], b)])) = not (occurs x b)
    | is_arrow _ = false
  fun binds (Sym (f, _)) = f = "Pi" orelse f = "Sigma" orelse f = "fn"
    | binds _ = false

  (* a term without outer parentheses *)
  fun shown_term t =
    case numeral t of SOME n => IntInf.toString n | NONE =>
    case t of
        Var x => shown_name x
      | Meta (m, args) => application (shown_name m) (List.map (fn a => ([], a)) args)
      | Par (m, args) => application (shown_name m) (List.map (fn a => ([], a)) args)
      | Sym ("Pi", [([], a), ([x], b)]) =>
          if occurs x b then g_greek_cap_pi ^ binder x a ^ ", " ^ body b
          else operand a ^ " " ^ g_rightwards_arrow ^ " " ^ shown_term b
      | Sym ("Sigma", [([], a), ([x], b)]) => g_greek_cap_sigma ^ binder x a ^ ", " ^ body b
      | Sym ("fn", [([], a), ([x], b)]) => g_greek_small_lamda ^ binder x a ^ ", " ^ body b
      | Sym ("app", [([], f), ([], a)]) => operand f ^ "(" ^ shown_term a ^ ")"
      | Sym ("Not", [([], Sym ("Eq", [([], a), ([], b)]))]) => operand a ^ infix_text s_neq ^ operand b
      | Sym ("Not", [([], Sym ("In", [([], a), ([], b)]))]) => operand a ^ infix_text s_notin ^ operand b
      | Sym ("Not", [([], a)]) => s_neg ^ operand a
      | Sym ("All", [([x], a)]) => g_for_all ^ shown_name x ^ ". " ^ body a
      | Sym ("Ex", [([x], a)]) => s_exis ^ shown_name x ^ ". " ^ body a
      | Sym ("AllIn", [([], b), ([x], a)]) => g_for_all ^ shown_name x ^ infix_text s_in ^ operand b ^ ". " ^ body a
      | Sym ("ExIn", [([], b), ([x], a)]) => s_exis ^ shown_name x ^ infix_text s_in ^ operand b ^ ". " ^ body a
      | Sym (f, args as [([], a), ([], b)]) =>
          (case infix_sign f of
               SOME sign => operand a ^ infix_text sign ^ operand b
             | NONE => application f args)
      | Sym (f, args) => application f args
  (* some signs of notation.ML carry a space *)
  and infix_text sign = " " ^ String.concat (String.tokens Char.isSpace sign) ^ " "
  and binder x a = "(" ^ shown_name x ^ " : " ^ shown_term a ^ ")"
  (* [WHY] (operator, 2026-12-26) What binds weaker than its surroundings stands in parentheses: a part of a term, behind
     a binder an arrow or a connective, and in a list of arguments a term whose binder is followed by a comma. *)
  and operand t = if binds t orelse is_infix t orelse is_quantified t then "(" ^ shown_term t ^ ")" else shown_term t
  and body t = if is_arrow t orelse (is_infix t andalso not (is_relation t)) then operand t else shown_term t
  (* (x. (B x)) is shown B, as the file may write it *)
  and argument (xs, Meta (m, args)) =
        if not (List.null xs) andalso args = List.map Var xs then shown_name m
        else String.concat (List.map (fn x => shown_name x ^ ". ") xs) ^ shown_term (Meta (m, args))
    | argument (xs, t) = String.concat (List.map (fn x => shown_name x ^ ". ") xs) ^
        (if binds t andalso not (is_arrow t) then operand t else shown_term t)
  and application f args = if List.null args then f else f ^ "(" ^ commas (List.map argument args) ^ ")"

  (* how a system writes its terms. operand: a term in a place where it may need parentheses; definition: the line of an abbreviation
     in the outline, from its name, its parameters and its body *)
  type notation = { term : Tm -> string, operand : Tm -> string, definition : string * Premise list * Tm -> string }
  val standard : notation = { term = shown_term, operand = operand, definition = fn (_, _, body) => shown_term body }

  fun typing (N : notation) t a = t ^ " : " ^ #operand N a
  fun premise N ({ name, params, ty } : Premise) =
    typing N (if List.null params then shown_name name
            else shown_name name ^ "(" ^ commas (List.map (fn (x, a) => typing N (shown_name x) a) params) ^ ")") ty
  fun rule_text (N : notation) ({ premises, subject, other, ty } : Rule) =
    (if List.null premises then "" else commas (List.map (premise N) premises) ^ " " ^ s_derives ^ " ") ^
    typing N (#operand N subject ^ (case other of NONE => "" | SOME u => " " ^ s_def_eqv ^ " " ^ #operand N u)) ty

  (* A rule is named by the symbol it is about and its section, as in eq_formation: a rule never has the name of a symbol (decision
     systems/rule-and-symbol-names). (A : S) |- A : type and (A : S) |- A : T have no symbol. *)
  fun rule_name (section, rule as { subject, ... } : Rule) =
    case subject of
        Sym _ => about rule ^ "_" ^ String.map Char.toLower section
      | _ => if section = "Introduction" then "inclusion" else "element_is_type"
  (* the second and later rules of one name get a number *)
  fun distinct names =
    let
      fun go (_, []) = []
        | go (earlier, n :: rest) =
            let val k = List.length (List.filter (fn m => m = n) earlier)
            in (if k = 0 then n else n ^ "_" ^ Int.toString (k + 1)) :: go (n :: earlier, rest) end
    in go ([], names) end

  fun badge_of section =
    case section of
        "Formation" => "Formation rule" | "Introduction" => "Introduction rule" | "Elimination" => "Elimination rule"
      | "Typing" => "Typing rule" | "Computation" => "Computation rule" | "Uniqueness" => "Uniqueness rule"
      | _ => raise Fail ("type_theory_pages.ML: unknown section " ^ section)
  (* The file in its own order: the headings "# = Title" and "# == Title" that a translator writes (mktd3/theories/library_to_obt.ML), and
     the names of the blocks. Every block begins a line. *)
  datatype line = Heading of int * string | BlockLine of string
  val block_words = ["Type", "Const", "Axm", "Thm", "Schema", "abbrevType", "abbrevFm", "abbrevTerm", "abbrevPrf"]
  fun lines_of text =
    List.mapPartial (fn l =>
      case String.tokens Char.isSpace l of
          "#" :: marks :: (title as _ :: _) =>
            if CharVector.all (fn c => c = #"=") marks then SOME (Heading (size marks, String.concatWith " " title)) else NONE
        | word :: name :: _ =>
            if String.isPrefix word l andalso List.exists (fn w => w = word) block_words then SOME (BlockLine name) else NONE
        | _ => NONE) (String.fields (fn c => c = #"\n") text)
in
  type notation = notation
  (* for library_rows.ML *)
  val (premise, rule_text, rule_name, distinct) = (premise, rule_text, rule_name, distinct)
  (* The pages of a theory file. source: how the pages name the file; path: from program/, or an absolute path; source_text: see
     MinimalSystemPages. kind_of: the kind, the folder and the badge of a theorem or an axiom, if they are not the usual ones.
     The entries that a label "checked" names (obt_labels.ML) show the system that checked them and the axioms that their proofs use.
     headings: the entries stand in the order of the file under its headings, and what comes before the first heading is in the sections of
     title; otherwise the sections are the Type blocks, the definitions, the axioms and the theorems. The abbreviations under the headings
     belong to the statements near them: each entry shows the definitions of those it uses, directly or through others, in lines "where ..."
     (decision mktd3/shown-statements).
     The other fields are those of publish_theory.
     articles: see MinimalSystemPages.publish; title: the heading of the section of a Type or Axm block; axioms: the Axm blocks that are axioms of the
     system, the others are rules of its type theory that the file states with parameters; operations: the Const blocks that are rules of the
     system and no definitions, each with a title *)
  fun publish_file {system, source, path, source_text, generator, subtitle, about = about_html, articles, title, axioms, operations,
                    notation = N : notation, headings, kind_of, entries} =
    let
      val (rule_text, premise, shown_term) = (rule_text N, premise N, #term N)
      val whole = theory_file_text path
      val blocks = read whole
      (* [WHY] The pages say "accepted", so a rejected block stops the export. *)
      val () = List.app (fn { block, part, problem, ... } : Verdict =>
        case problem of NONE => ()
          | SOME m => raise Fail (source ^ ", " ^ block ^ ", " ^ part ^ ": " ^ m)) (checkBlocks blocks)

      val origins = ObtLabels.origins whole
      val () = case ObtLabels.originFaults blocks origins of
                   [] => () | faults => raise Fail (source ^ ": " ^ String.concatWith "; " faults)
      val origin_table : (string * ObtLabels.origin) list HashArray.hash = HashArray.hash 4096
      fun origins_of name = Option.getOpt (HashArray.sub (origin_table, name), [])
      val () = List.app (fn (o1 as (name, _)) => HashArray.update (origin_table, name, origins_of name @ [o1])) origins
      fun axioms_of name = case origins_of name of (_, { axioms, ... }) :: _ => axioms | [] => []
      (* [WHY] A system without axioms has no such row: each page would say "none". *)
      val used_axioms = ObtLabels.axiomsUsed (fn name => List.exists (fn a => a = name) axioms) blocks
      fun axioms_field name = if List.null axioms then [] else [MinimalSystemPages.axioms_used (used_axioms name)]
      val stage2 = "the type checker of theory files, " ^ shown "program/obt/obt_type_checker.ML"
      (* the system that checked the entry before it was written into the file, and its axioms *)
      fun origin_fields name =
        case origins_of name of
            [] => []
          | found => [("Checked by", commas (List.map (#system o #2) found) ^ ", and " ^ stage2 ^ ", when this page was generated."),
                      MinimalSystemPages.axioms_used (axioms_of name)]

      (* the abbreviations under the headings, and those that a term uses, each once, one before those that it uses itself *)
      val under_headings : (string * Premise list * Tm) HashArray.hash = HashArray.hash 1024
      val () =
        if not headings then ()
        else
          let
            fun after (Heading _ :: rest) = rest | after (_ :: rest) = after rest | after [] = []
            val names : unit HashArray.hash = HashArray.hash 4096
            val () = List.app (fn BlockLine n => HashArray.update (names, n, ()) | _ => ()) (after (lines_of whole))
          in List.app (fn AbbrevBlock (word, name, premises, _, body) =>
                          if word <> "abbrevPrf" andalso isSome (HashArray.sub (names, name))
                          then HashArray.update (under_headings, name, (name, premises, body)) else ()
                        | _ => ()) blocks end
      fun used found [] = List.rev found
        | used found (t :: todo) =
            let val new = List.filter (fn n => isSome (HashArray.sub (under_headings, n)) andalso not (List.exists (fn m => m = n) found))
                                      (List.rev (ObtLabels.namesIn t))
            in used (List.rev new @ found) (todo @ List.map (fn n => #3 (valOf (HashArray.sub (under_headings, n)))) new) end
      fun where_lines (t : Tm list) = List.map (fn n => #definition N (valOf (HashArray.sub (under_headings, n)))) (used [] t)
      fun where_field t = case where_lines t of [] => [] | lines => [("where", String.concat (List.map formula_cell lines))]
      (* the terms that an entry shows in the outline *)
      fun types_of (premises : Premise list) = List.concat (List.map (fn { params, ty, ... } => List.map #2 params @ [ty]) premises)
      val shown_terms : Tm list HashArray.hash = HashArray.hash 4096
      fun shows (name, ts) = HashArray.update (shown_terms, name, ts)
      val () = List.app (fn TheoremBlock (name, t, _) => shows (name, [t])
                          | SchemaBlock (name, premises, t, _) => shows (name, types_of premises @ [t])
                          | AxiomBlock (name, premises, t) => shows (name, types_of premises @ [t])
                          | AbbrevBlock ("abbrevPrf", name, premises, SOME t, _) => shows (name, types_of premises @ [t])
                          | AbbrevBlock (_, name, _, _, t) => shows (name, [t])
                          | _ => ()) blocks
      fun below name = case HashArray.sub (shown_terms, name) of NONE => [] | SOME t => where_lines t

      val in_file = theory_file_link from_record system source
      val assumed = "Assumed. The type checker of theory files accepted it as well formed when this page was generated."
      fun is_operation ((name, _) :: _) = List.exists (fn c => c = name) operations
        | is_operation [] = false
      val rules = List.concat (List.map
        (fn TypeBlock (b, sections) => List.concat (List.map (fn (s, rs) => List.map (fn r => (b, s, r)) rs) sections)
          | ConstBlock (typings, computations) =>
              if is_operation typings
              then List.map (fn (_, r) => (#1 (hd typings), "Typing", r)) typings @
                   List.map (fn r => (#1 (hd typings), "Computation", r)) computations
              else []
          | _ => []) blocks)
      val named = ListPair.zip (distinct (List.map (fn (_, s, r) => rule_name (s, r)) rules), rules)

      (* a symbol -> the first rule that gives it a type *)
      val introduced : string HashArray.hash = HashArray.hash 1024
      val () = List.app (fn (name, (_, section, rule as { subject, ... } : Rule)) =>
        case (subject, section) of
            (_, "Computation") => () | (_, "Uniqueness") => ()
          | (Sym (f, _), _) => if isSome (HashArray.sub (introduced, f)) then () else HashArray.update (introduced, f, name)
          | _ => ()) named
      fun entry_of symbol = HashArray.sub (introduced, symbol)
      (* [WHY] The page of a rule lists the proofs that cite it, and a proof names the symbol. *)
      val citations = List.map (fn (user, cited) => (user, List.map (fn n => Option.getOpt (entry_of n, n)) cited)) (ObtLabels.citations blocks)

      (* an axiom that gives a symbol a type and is no statement, such as choice of LEAN4, is a Const block that is named in axioms *)
      fun rule_record (name, (b, section, rule)) num =
        if section = "Typing" andalso List.exists (fn a => a = b) axioms
        then {kind = "Axm", folder = "axioms", badge = ("badge-axiom", "Axiom"), num = num, name = name,
              fields = [("Axiom", formula_cell (rule_text rule)), ("Block of the file", shown b), ("Status", assumed), ("Source", in_file)],
              text = rule_text rule}
        else
        {kind = "Rul", folder = "rules", badge = ("badge-def", badge_of section), num = num, name = name,
         fields = [("Rule", formula_cell (rule_text rule)), ("Block of the file", shown b), ("Status", assumed),
                   ("Source", in_file)],
         text = rule_text rule}
      (* [WHY] An axiom with parameters is cited with all of them, as the type checker declares it. *)
      fun axiom_record (name, premises, st) num =
        let
          val is_axiom = List.exists (fn a => a = name) axioms
          val subject = Sym (name, List.map (fn { name = p, params, ... } : Premise =>
            (List.map #1 params, Meta (p, List.map (Var o #1) params))) premises)
          val text = rule_text { premises = premises, subject = subject, other = NONE, ty = st }
        in
          let
            val (kind, folder, badge) = Option.getOpt (kind_of name,
              if is_axiom then ("Axm", "axioms", ("badge-axiom", "Axiom")) else ("Rul", "rules", ("badge-def", "Rule")))
          in
            {kind = kind, folder = folder, badge = badge, num = num, name = name,
             fields = [(if is_axiom then "Axiom" else "Rule", formula_cell text)] @ where_field (types_of premises @ [st]) @
                      (case origin_fields name of [] => [("Status", assumed)] | fields => fields) @ [("Source", in_file)],
             text = text}
          end
        end
      fun parameters premises = if List.null premises then [] else [("Parameters", formula_cell (commas (List.map premise premises)))]
      fun theorem_record (name, premises, statement) num =
        let val (kind, folder, badge) = Option.getOpt (kind_of name,
              ("Thm", "theorems", ("badge-theorem", if List.null premises then "Theorem" else "Theorem with parameters")))
        in
        {kind = kind, folder = folder, badge = badge, num = num, name = name,
         fields = parameters premises @
                  [("Statement", formula_cell (shown_term statement))] @ where_field (types_of premises @ [statement]) @
                  (case origin_fields name of
                       [] => [("Check", "The type checker of theory files, " ^ shown "program/obt/obt_type_checker.ML" ^
                                        ", accepted the proof when this page was generated. " ^ system ^ " has no pedestal.")] @ axioms_field name
                     | fields => fields) @
                  [("Source", in_file)],
         text = (if List.null premises then "" else commas (List.map premise premises) ^ " " ^ s_derives ^ " ") ^ shown_term statement}
        end

      (* a constant with the computation rules about it; rules: those of its block. [WHY] The rule of a class that is given by its members is
         about "In": it belongs to the only constant of the block. *)
      fun constant_record (alone, rules) (name, typing) num =
        let val equations = List.map rule_text (if alone then rules else List.filter (fn r => about r = name) rules) in
          {kind = "Def", folder = "definitions", badge = ("badge-def", "Definition"), num = num, name = name,
           fields = [("Type", formula_cell (rule_text typing)), (if null equations then ("Status", "Primitive: it has no computation rule.")
                      else ("Computation", String.concat (List.map formula_cell equations)))] @
                    origin_fields name @ [("Source", in_file)],
           text = if null equations then rule_text typing else String.concatWith "; " equations}
        end

      (* an abbreviation: a proof one is proved as a theorem, the others are definitions *)
      fun abbreviation_record (word, name, premises, ty, body) num =
        let val proof = word = "abbrevPrf" in
          {kind = if proof then "Thm" else "Def", folder = if proof then "theorems" else "definitions",
           badge = if proof then ("badge-theorem", "Abbreviation of a proof") else ("badge-def", "Abbreviation"),
           num = num, name = name,
           fields = parameters premises @
                    (case ty of SOME a => [(if proof then "Statement" else "Type", formula_cell (shown_term a))] | NONE => []) @
                    [(if proof then "Proof" else "Stands for", formula_cell (shown_term body))] @ where_field (case (proof, ty) of (true, SOME a) => types_of premises @ [a, body] | _ => [body]) @
                    origin_fields name @ [("Source", in_file)],
           (* [WHY] The statement of a proof with parameters holds under them only: they stand before it. *)
           text = if proof then (if List.null premises then "" else commas (List.map premise premises) ^ " " ^ s_derives ^ " ") ^
                                shown_term (Option.getOpt (ty, body)) else #definition N (name, premises, body)}
        end
      fun definition_records (AbbrevBlock a) = [abbreviation_record a]
        | definition_records (ConstBlock (typings, computations)) =
            if is_operation typings then [] else List.map (constant_record (List.length typings = 1, computations)) typings
        | definition_records _ = []
      (* the Type and Axm blocks and the operations in the order of the file; neighbours with one title share a section *)
      fun merge ((t, rs) :: (t', rs') :: rest) = if t = t' then merge ((t, rs @ rs') :: rest) else (t, rs) :: merge ((t', rs') :: rest)
        | merge groups = groups
      fun rules_of b = List.map rule_record (List.filter (fn (_, (b', _, _)) => b' = b) named)
      fun rule_records (TypeBlock (b, _)) = SOME (b, rules_of b)
        | rule_records (ConstBlock (typings as (b, _) :: _, _)) = if is_operation typings then SOME (b, rules_of b) else NONE
        | rule_records (AxiomBlock (a as (name, _, _))) = SOME (name, [axiom_record a])
        | rule_records _ = NONE
      fun theorem_records (TheoremBlock (name, st, _)) = [theorem_record (name, [], st)]
        | theorem_records (SchemaBlock (name, premises, st, _)) = [theorem_record (name, premises, st)]
        | theorem_records _ = []

      (* without headings: the rules, the definitions, the axioms, which may use them, and the theorems *)
      fun sections_by_kind () =
        let
          val type_sections = merge (List.mapPartial (Option.map (fn (b, rs) => (title b, rs)) o rule_records) blocks)
          val definitions = List.concat (List.map definition_records blocks)
          val (axiom_sections, rule_sections) = List.partition (fn (t, _) => List.exists (fn a => title a = t) axioms) type_sections
        in
          List.map (fn (t, rs) => (1, t, rs))
            (rule_sections @ (if List.null definitions then [] else [("Definitions", definitions)]) @
             axiom_sections @ [("Theorems", List.concat (List.map theorem_records blocks))])
        end
      (* with headings: the order of the file. A heading without an entry before the next one of its level or above is left out. *)
      fun sections_by_headings lines =
        let
          fun records block =
            (case rule_records block of SOME (_, rs) => rs | NONE => []) @ definition_records block @ theorem_records block
          fun name_of block = hd (ObtLabels.declared [block])
          fun go ([], [], done) = List.rev done
            | go (Heading (level, t) :: rest, bs, done) = go (rest, bs, (level, t, []) :: done)
            | go (BlockLine name :: rest, b :: bs, done) =
                if name <> name_of b then raise Fail (source ^ ": the block " ^ name_of b ^ " does not begin a line")
                else
                  (case done of
                       (0, t, rs) :: others =>
                         if t = title name then go (rest, bs, (0, t, rs @ records b) :: others)
                         else go (rest, bs, (0, title name, records b) :: done)
                     | [] => go (rest, bs, [(0, title name, records b)])
                     | (level, t, rs) :: others => go (rest, bs, (level, t, rs @ records b) :: others))
            | go _ = raise Fail (source ^ ": a block does not begin a line")
          val found = go (lines, blocks, [])
          fun filled (_, []) = false
            | filled (level, (l, _, rs) :: rest) = l > level andalso (not (null rs) orelse filled (level, rest))
          fun keep [] = []
            | keep ((section as (level, _, rs)) :: rest) = if null rs andalso not (filled (level, rest)) then keep rest else section :: keep rest
        in List.map (fn (level, t, rs) => (Int.max (1, level), t, rs)) (keep found) end
      val sections = if headings then sections_by_headings (lines_of whole) else sections_by_kind ()
      val levels = Vector.fromList (List.map #1 sections)
      fun json_texts names = "[" ^ commas (List.map (fn n => "\"" ^ json_escape n ^ "\"") names) ^ "]"
      fun json ({ name, ... } : record) =
        (case below name of [] => [] | lines => [("where", json_texts (List.map MarkedSigns.plain lines))]) @
        (case origins_of name of
            [] => []
          | found => [("checked_by", json_texts (List.map (#system o #2) found)), ("axioms_used", json_texts (axioms_of name))])
    in
      publish_with
        {labels = ObtLabels.labels whole, levels = fn i => Vector.sub (levels, i - 1), theory_file = SOME (path, source),
         below = List.map (fn line => "where " ^ line) o below, json = json,
         also_in = fn name => List.filter (fn s => s <> system) (List.map (#system o #2) (origins_of name)), entry_of = entry_of, entries = entries}
        {system = system, generator = generator, source = source, source_text = source_text,
         subtitle = subtitle, articles = articles, citations = citations,
         about = about_html ^
           htP ("The entries are read from the theory file " ^ theory_file_link from_index system source ^ ". A rule is written with its premises before " ^
                s_derives ^ "; A : type says that A is a type."),
         sections = ListPair.map (fn (i, (_, t, rs)) => (t, records_of i rs)) (upto (List.length sections), sections)}
    end

  fun publish_theory {system, file, generator, subtitle, about, articles, title, axioms, operations} =
    publish_file {system = system, source = "program/obt/" ^ file, path = "obt/" ^ file, source_text = NONE, generator = generator,
                  subtitle = subtitle, about = about, articles = articles, title = title, axioms = axioms, operations = operations,
                  notation = standard, headings = false, kind_of = fn _ => NONE, entries = #entries no_extras}
end
end;
