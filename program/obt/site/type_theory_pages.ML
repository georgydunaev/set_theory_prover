(* program/obt/site/type_theory_pages.ML: the pages and data files of a type theory without a pedestal
   (ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE) or of Metamath, in the layout of shared/html/minimal_system_pages.ML. Every record is read from the theory
   file after program/obt/obt_type_checker.ML has accepted it: one section for each Type block of the file, one
   record for each rule and each Axm block, the definitions (Const and abbreviations), and the theorems
   (Thm and Schema) with their proofs.
   Loaded by the generators of these systems, after html_common.ML,
   minimal_system_pages.ML and obt_type_checker.ML. *)

structure TypeTheoryPages =
struct
local
  open ObtTypeChecker MinimalSystemPages

  fun commas xs = String.concatWith ", " xs
  (* [WHY] a binder that the type checker opened has a % in its name *)
  fun shown_name x = hd (String.fields (fn c => c = #"%") x)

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
      | Meta (m, args) => application m (List.map (fn a => ([], a)) args)
      | Par (m, args) => application m (List.map (fn a => ([], a)) args)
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
        if not (List.null xs) andalso args = List.map Var xs then m
        else String.concat (List.map (fn x => shown_name x ^ ". ") xs) ^ shown_term (Meta (m, args))
    | argument (xs, t) = String.concat (List.map (fn x => shown_name x ^ ". ") xs) ^
        (if binds t andalso not (is_arrow t) then operand t else shown_term t)
  and application f args = if List.null args then f else f ^ "(" ^ commas (List.map argument args) ^ ")"
  and typing t a = t ^ " : " ^ operand a

  fun premise ({ name, params, ty } : Premise) =
    typing (if List.null params then name
            else name ^ "(" ^ commas (List.map (fn (x, a) => typing (shown_name x) a) params) ^ ")") ty
  fun rule_text ({ premises, subject, other, ty } : Rule) =
    (if List.null premises then "" else commas (List.map premise premises) ^ " " ^ s_derives ^ " ") ^
    typing (operand subject ^ (case other of NONE => "" | SOME u => " " ^ s_def_eqv ^ " " ^ operand u)) ty

  (* A rule is named by the symbol it is about. (A : S) |- A : type and (A : S) |- A : T have no symbol. *)
  fun rule_name (section, rule as { subject, ... } : Rule) =
    case subject of
        Sym _ => about rule ^ (if section = "Computation" orelse section = "Uniqueness"
                               then "_" ^ String.map Char.toLower section else "")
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

  (* the names that a term uses, each once *)
  fun names_in t =
    let
      fun add (n, acc) = if List.exists (fn m => m = n) acc then acc else n :: acc
      fun go (Var _, acc) = acc
        | go (Sym (f, args), acc) = List.foldl (fn ((_, a), acc) => go (a, acc)) (add (f, acc)) args
        | go (Meta (_, args), acc) = List.foldl go acc args
        | go (Par (_, args), acc) = List.foldl go acc args
    in go (t, []) end
in
  (* the theorems of a theory file with the names that their proofs cite *)
  fun citations_of blocks = List.mapPartial
    (fn TheoremBlock (name, _, proof) => SOME (name, names_in proof)
      | SchemaBlock (name, _, _, proof) => SOME (name, names_in proof)
      | AbbrevBlock ("abbrevPrf", name, _, _, proof) => SOME (name, names_in proof)
      | _ => NONE) blocks

  (* articles: see MinimalSystemPages.publish; title: the heading of the section of a Type or Axm block; axioms: the Axm blocks that are axioms of the
     system, the others are rules of its type theory that the file states with parameters; operations: the Const blocks that are rules of the
     system and no definitions, each with a title *)
  fun publish_theory {system, file, generator, subtitle, about = about_html, articles, title, axioms, operations} =
    let
      val source = "program/obt/" ^ file
      val blocks = read (theory_file_text ("obt/" ^ file))
      (* [WHY] The pages say "accepted", so a rejected block stops the export. *)
      val () = List.app (fn { block, part, problem, ... } : Verdict =>
        case problem of NONE => ()
          | SOME m => raise Fail (source ^ ", " ^ block ^ ", " ^ part ^ ": " ^ m)) (checkBlocks blocks)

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

      fun rule_record (name, (b, section, rule)) num =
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
          {kind = if is_axiom then "Axm" else "Rul", folder = if is_axiom then "axioms" else "rules",
           badge = if is_axiom then ("badge-axiom", "Axiom") else ("badge-def", "Rule"), num = num, name = name,
           fields = [(if is_axiom then "Axiom" else "Rule", formula_cell text), ("Status", assumed), ("Source", in_file)],
           text = text}
        end
      fun parameters premises = if List.null premises then [] else [("Parameters", formula_cell (commas (List.map premise premises)))]
      fun theorem_record (name, premises, statement) num =
        {kind = "Thm", folder = "theorems",
         badge = ("badge-theorem", if List.null premises then "Theorem" else "Theorem with parameters"), num = num, name = name,
         fields = parameters premises @
                  [("Statement", formula_cell (shown_term statement)),
                   ("Check", "The type checker of theory files, " ^ shown "program/obt/obt_type_checker.ML" ^
                             ", accepted the proof when this page was generated. " ^ system ^ " has no pedestal."),
                   ("Source", in_file)],
         text = (if List.null premises then "" else commas (List.map premise premises) ^ " " ^ s_derives ^ " ") ^ shown_term statement}

      (* a constant with the computation rules about it *)
      fun constant_record computations (name, typing) num =
        let val equations = List.map rule_text (List.filter (fn r => about r = name) computations) in
          {kind = "Def", folder = "definitions", badge = ("badge-def", "Definition"), num = num, name = name,
           fields = [("Type", formula_cell (rule_text typing)), ("Computation", String.concat (List.map formula_cell equations)),
                     ("Source", in_file)],
           text = String.concatWith "; " equations}
        end

      (* an abbreviation: a proof one is proved as a theorem, the others are definitions *)
      fun abbreviation_record (word, name, premises, ty, body) num =
        let val proof = word = "abbrevPrf" in
          {kind = if proof then "Thm" else "Def", folder = if proof then "theorems" else "definitions",
           badge = if proof then ("badge-theorem", "Abbreviation of a proof") else ("badge-def", "Abbreviation"),
           num = num, name = name,
           fields = parameters premises @
                    (case ty of SOME a => [(if proof then "Statement" else "Type", formula_cell (shown_term a))] | NONE => []) @
                    [(if proof then "Proof" else "Stands for", formula_cell (shown_term body)), ("Source", in_file)],
           text = shown_term body}
        end
      val definitions = List.concat (List.map
        (fn AbbrevBlock a => [abbreviation_record a]
          | ConstBlock (typings, computations) =>
              if is_operation typings then [] else List.map (constant_record computations) typings
          | _ => []) blocks)
      (* the Type and Axm blocks and the operations in the order of the file; neighbours with one title share a section *)
      fun merge ((t, rs) :: (t', rs') :: rest) = if t = t' then merge ((t, rs @ rs') :: rest) else (t, rs) :: merge ((t', rs') :: rest)
        | merge groups = groups
      fun rules_of b = (title b, List.map rule_record (List.filter (fn (_, (b', _, _)) => b' = b) named))
      val type_sections = merge (List.mapPartial
        (fn TypeBlock (b, _) => SOME (rules_of b)
          | ConstBlock (typings as (b, _) :: _, _) => if is_operation typings then SOME (rules_of b) else NONE
          | AxiomBlock (a as (name, _, _)) => SOME (title name, [axiom_record a])
          | _ => NONE) blocks)
      val theorems = List.mapPartial
        (fn TheoremBlock (name, st, _) => SOME (theorem_record (name, [], st))
          | SchemaBlock (name, premises, st, _) => SOME (theorem_record (name, premises, st))
          | _ => NONE) blocks
      (* the axioms after the definitions, which they may use *)
      val (axiom_sections, rule_sections) = List.partition (fn (t, _) => List.exists (fn a => title a = t) axioms) type_sections
      val sections = rule_sections @ (if List.null definitions then [] else [("Definitions", definitions)]) @
                     axiom_sections @ [("Theorems", theorems)]
    in
      publish
        {system = system, generator = generator, source = source, source_text = NONE,
         subtitle = subtitle, articles = articles, citations = citations_of blocks,
         about = about_html ^
           htP ("The entries are read from the theory file " ^ theory_file_link from_index system source ^ ". A rule is written with its premises before " ^
                s_derives ^ "; A : type says that A is a type."),
         sections = ListPair.map (fn (i, (t, rs)) => (t, records_of i rs)) (upto (List.length sections), sections)}
    end
end
end;
