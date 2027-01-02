(* program/obt/site/type_theory_pages.ML: the pages and data files of a theory file: of MKTD3 (mktd3_pages.ML), and of a type theory without a pedestal
   (ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE, ZFCT, MKTD1B) or of Metamath, in the layout of shared/html/minimal_system_pages.ML. Every record is read from the theory
   file after program/obt/obt_type_checker.ML has accepted it: one section for each Type block of the file, one
   record for each Type block with its rules (type_declarations.ML) and each Axm block, the definitions (Const and abbreviations), and the theorems
   (Thm and Schema) with their proofs.
   Loaded by the generators of these systems, after html_common.ML,
   minimal_system_pages.ML and obt_type_checker.ML. *)

use "obt/obt_labels.ML";
use "obt/site/type_declarations.ML";

structure TypeTheoryPages =
struct
local
  open ObtTypeChecker MinimalSystemPages

  structure M = MarkedSigns

  fun commas xs = String.concatWith ", " xs

  fun numeral (Sym ("0", [])) : IntInf.int option = SOME 0
    | numeral (Sym ("succ", [([], n)])) = Option.map (fn k => k + 1) (numeral n)
    | numeral _ = NONE

  (* some signs of notation.ML carry a space *)
  fun bare sign = String.concat (String.tokens Char.isSpace sign)
  (* a sign that the entry of the symbol explains, and a sign of the judgements, which the glossary explains *)
  fun sign symbol title (unicode, ascii) = M.sign {unicode = bare unicode, ascii = ascii, meaning = M.Entry symbol, title = title}
  fun judgement title (unicode, ascii) = M.sign {unicode = bare unicode, ascii = ascii, meaning = M.Page "glossary/math.html#judgement", title = title}

  (* [WHY] The symbols of logic and of class theory are shown with their signs, as in the outlines of the other systems.
     The names are those of the theory files; a symbol with another number of arguments, such as Eq of a type theory, is
     shown as an application. *)
  fun infix_sign f =
    let fun is title forms = SOME (sign f title forms) in
      case f of
          "Implies" => is "implies" (s_impl, "->") | "And" => is "and" (s_and, "/\\") | "Or" => is "or" (s_or, "\\/")
        | "Iff" => is "if and only if" (s_iff, "<->") | "In" => is "is an element of" (s_in, "in") | "Eq" => is "equality" ("=", "=")
        | "Subclass" => is "is a subclass of" (s_sub, "c=") | _ => NONE
    end
  fun negated f = if f = "Eq" then sign "Eq" "is not equal to" (s_neq, "/=") else sign "In" "is not an element of" (s_notin, "notin")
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

  (* A term without outer parentheses. scope: see MarkedSigns; a variable leads to its declaration, every other sign to its entry. *)
  fun shown_term (scope : M.scope) t =
    let
      val (shown, operand) = (shown_term scope, operand scope)
      fun word f w = sign f "" (w, w)
      (* opening, the variable x, closing, and the body, in which x is bound *)
      fun binder opening x closing b = let val (x, inner) = M.bind scope x in opening ^ x ^ closing ^ body inner b end
      fun typed opening x a b = binder (opening ^ "(") x (" : " ^ shown a ^ "), ") b
      fun infixed a sign b = operand a ^ " " ^ sign ^ " " ^ operand b
      (* the arguments a of f in the parentheses of the entry *)
      fun application f shown_f args =
        if List.null args then shown_f else shown_f ^ word f "(" ^ commas (List.map (argument scope) args) ^ word f ")"
      fun premise m args =
        if List.null args then M.use_of scope m else M.use_of scope m ^ "(" ^ commas (List.map (fn a => argument scope ([], a)) args) ^ ")"
      val (for_all, there_exists) = ((g_for_all, "forall "), (s_exis, "exists "))
      fun bounded f opening x b a = binder (opening) x (" " ^ sign f "is an element of" (s_in, "in") ^ " " ^ operand b ^ ". ") a
    in
    case numeral t of SOME n => word (if n = 0 then "0" else "succ") (IntInf.toString n) | NONE =>
    case t of
        Var x => M.use_of scope x
      | Meta (m, args) => premise m args
      | Par (m, args) => premise m args
      | Sym ("Pi", [([], a), ([x], b)]) =>
          if occurs x b then typed (sign "Pi" "dependent function type" (g_greek_cap_pi, "Pi ")) x a b
          else operand a ^ " " ^ sign "Pi" "function type" (g_rightwards_arrow, "->") ^ " " ^ shown b
      | Sym ("Sigma", [([], a), ([x], b)]) => typed (sign "Sigma" "dependent pair type" (g_greek_cap_sigma, "Sigma ")) x a b
      | Sym ("fn", [([], a), ([x], b)]) => typed (sign "fn" "function" (g_greek_small_lamda, "fn ")) x a b
      | Sym ("app", [([], f), ([], a)]) => operand f ^ word "app" "(" ^ shown a ^ word "app" ")"
      | Sym ("Not", [([], Sym (f as "Eq", [([], a), ([], b)]))]) => infixed a (negated f) b
      | Sym ("Not", [([], Sym (f as "In", [([], a), ([], b)]))]) => infixed a (negated f) b
      | Sym ("Not", [([], a)]) => sign "Not" "not" (s_neg, "~") ^ operand a
      | Sym ("All", [([x], a)]) => binder (sign "All" "for all" for_all) x ". " a
      | Sym ("Ex", [([x], a)]) => binder (sign "Ex" "there exists" there_exists) x ". " a
      | Sym ("AllIn", [([], b), ([x], a)]) => bounded "AllIn" (sign "AllIn" "for all elements" for_all) x b a
      | Sym ("ExIn", [([], b), ([x], a)]) => bounded "ExIn" (sign "ExIn" "there exists an element" there_exists) x b a
      | Sym (f, args as [([], a), ([], b)]) =>
          (case infix_sign f of SOME sign => infixed a sign b | NONE => application f (word f f) args)
      | Sym (f, args) => application f (word f f) args
    end
  (* [WHY] (operator, 2026-12-26) What binds weaker than its surroundings stands in parentheses: a part of a term, behind
     a binder an arrow or a connective, and in a list of arguments a term whose binder is followed by a comma. *)
  and operand scope t = if binds t orelse is_infix t orelse is_quantified t then "(" ^ shown_term scope t ^ ")" else shown_term scope t
  and body scope t = if is_arrow t orelse (is_infix t andalso not (is_relation t)) then operand scope t else shown_term scope t
  (* (x. (B x)) is shown B, as the file may write it *)
  and argument scope (xs, t) =
    case (xs, t) of
        (_ :: _, Meta (m, args)) => if args = List.map Var xs then M.use_of scope m else under_binders scope (xs, t)
      | _ => under_binders scope (xs, t)
  and under_binders scope ([], t) = if binds t andalso not (is_arrow t) then operand scope t else shown_term scope t
    | under_binders scope (x :: xs, t) = let val (x, inner) = M.bind scope x in x ^ ". " ^ under_binders inner (xs, t) end

  (* how a system writes its terms, in a scope. operand: a term in a place where it may need parentheses; definition: the line of an
     abbreviation in the outline, from its name, its parameters and its body *)
  type notation = { term : M.scope -> Tm -> string, operand : M.scope -> Tm -> string, definition : string * Premise list * Tm -> string }
  val standard : notation = { term = shown_term, operand = operand, definition = fn (_, _, body) => shown_term [] body }

  (* t : a, where a may be the word type *)
  fun typing (N : notation) scope t a =
    t ^ " " ^ judgement "has the type" (":", ":") ^ " " ^
    (case a of Sym ("type", []) => judgement "is a type" ("type", "type") | _ => #operand N scope a)
  (* the names with their types, one after the other, each in the scope of those before it *)
  fun declared one scope items =
    let val (shown, scope) = List.foldl (fn (item, (shown, scope)) => let val (s, scope) = one scope item in (s :: shown, scope) end) ([], scope) items
    in (commas (List.rev shown), scope) end
  fun premise N scope ({ name, params, ty } : Premise) =
    let
      fun param scope (x, a) = let val (shown, inner) = M.bind scope x in (typing N scope shown a, inner) end
      val (shown_params, inner) = declared param scope params
      val (shown, after) = M.bind scope name
    in (typing N inner (if List.null params then shown else shown ^ "(" ^ shown_params ^ ")") ty, after) end
  (* the premises, the turnstile and what is said in their scope *)
  fun under N premises said =
    if List.null premises then said []
    else let val (shown, scope) = declared (premise N) [] premises in shown ^ " " ^ judgement "follows from the premises before it" (s_derives, "|-") ^ " " ^ said scope end
  fun judged (N : notation) ({ subject, other, ty, ... } : Rule) scope =
    typing N scope (#operand N scope subject ^ (case other of NONE => "" | SOME u =>
      " " ^ judgement "is equal by definition to" (s_def_eqv, "=COMP=") ^ " " ^ #operand N scope u)) ty
  fun rule_text (N : notation) (rule as { premises, ... } : Rule) = under N premises (judged N rule)

  structure D = TypeDeclarations
  (* A Type block as an entry: the line of its name, which has the parameters, and its rules without them.
     [WHY] The parameters are the first premises of each rule. They are declared once, so in every rule a sign of a parameter leads to
     the line of the name. *)
  fun declaration (N : notation) (b, sections : (string * Rule list) list, written : D.written) : string * MinimalSystemPages.part list =
    let
      val count = #parameters written
      val parameters = case List.concat (List.map #2 sections) of [] => [] | { premises, ... } :: _ => List.take (premises, count)
      val (shown, scope) = List.foldl (fn (p, (shown, scope)) => let val (s, scope) = premise N scope p in ("(" ^ s ^ ")" :: shown, scope) end) ([], []) parameters
      fun text (rule as { premises, ... } : Rule) =
        case List.drop (premises, count) of
            [] => judged N rule scope
          | own => let val (premises, inner) = declared (premise N) scope own
                   in premises ^ " " ^ judgement "follows from the premises before it" (s_derives, "|-") ^ " " ^ judged N rule inner end
      (* the comments and the rules in the order of the file; a section without a rule is named with the comment that says why *)
      fun section (_, [], [], done) = List.rev done
        | section (s, D.Remark line :: rest, rules, done) = section (s, rest, rules, RemarkPart line :: done)
        | section (s, D.Rule :: rest, rule :: rules, done) = section (s, rest, rules, RulePart rule :: done)
        | section (s, _, _, _) = raise Fail ("type_theory_pages.ML: the rules of " ^ b ^ ", " ^ s ^ " were not found in the text")
      fun until (item as D.Section _) = false | until _ = true
      fun front (x :: xs) = if until x then let val (a, rest) = front xs in (x :: a, rest) end else ([], x :: xs) | front [] = ([], [])
      fun parts (D.Section s :: items, (s', rules) :: sections) =
            let
              val (own, rest) = front items
              val () = if s = s' then () else raise Fail ("type_theory_pages.ML: the sections of " ^ b ^ " were not found in the text")
              val named = ListPair.zip (D.names (b, s, rules), List.map text rules)
            in
              (if null rules then [EmptyPart (b ^ "." ^ D.short s, List.mapPartial (fn D.Remark line => SOME line | _ => NONE) own)]
               else section (s, own, named, [])) @ parts (rest, sections)
            end
        | parts ([], []) = []
        | parts _ = raise Fail ("type_theory_pages.ML: the sections of " ^ b ^ " were not found in the text")
    in (String.concatWith " " (List.rev shown), List.map RemarkPart (#above written) @ parts (#items written, sections)) end

  (* The rules of a Const block that are rules of the system: each belongs to a constant of the block, as in wn.typing. *)
  fun constant_rules (typings : (string * Rule) list, computations : Rule list) =
    let
      val first = #1 (hd typings)
      fun owner rule = case #subject rule of Sym (f, _) => if List.exists (fn (n, _) => n = f) typings then f else first | _ => first
      fun of_constant (name, typing) =
        let val own = List.filter (fn r => owner r = name) computations
        in (hd (D.names (name, "Typing", [typing])), "Typing", typing) ::
           ListPair.map (fn (n, r) => (n, "Computation", r)) (D.names (name, "Computation", own), own) end
    in List.concat (List.map of_constant typings) end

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

  (* The headings "# ==== title ====" of a file written by hand: (the name of a block, the heading above it) *)
  fun written_headings text =
    let
      fun capital t = case String.explode t of c :: cs => String.implode (Char.toUpper c :: cs) | [] => t
      fun go ([], _, done) = List.rev done
        | go (l :: rest, above, done) =
            (case String.tokens Char.isSpace l of
                 "#" :: "====" :: more =>
                   (case List.rev more of
                        "====" :: (title as _ :: _) => go (rest, SOME (capital (String.concatWith " " (List.rev title))), done)
                      | _ => go (rest, above, done))
               | word :: name :: _ =>
                   if String.isPrefix word l andalso List.exists (fn w => w = word) block_words
                   then go (rest, above, case above of SOME t => (name, t) :: done | NONE => done) else go (rest, above, done)
               | _ => go (rest, above, done))
    in go (String.fields (fn c => c = #"\n") text, NONE, []) end
in
  type notation = notation
  (* for library_rows.ML *)
  val (under, rule_text, declaration, constant_rules) = (under, rule_text, declaration, constant_rules)
  (* The pages of a theory file. source: how the pages name the file; path: from program/, or an absolute path; source_text: see
     MinimalSystemPages. kind_of: the kind, the folder and the badge of a theorem or an axiom, if they are not the usual ones.
     The entries that a label "checked" names (obt_labels.ML) show the system that checked them and the axioms that their proofs use.
     headings: the entries stand in the order of the file under its headings, and what comes before the first heading is in the sections of
     title; otherwise the sections are the Type blocks, the definitions, the axioms and the theorems, these under the headings "# ==== title ===="
     of the file, and each entry has its comment. The abbreviations under the headings
     belong to the statements near them, and so do those that abbreviations names, wherever they stand: each entry shows the definitions of those it uses, directly or through others, in lines "where ..."
     (decision mktd3/shown-statements).
     The other fields are those of publish_theory.
     articles: see MinimalSystemPages.publish; title: the heading of the section of a Type or Axm block; axioms: the Axm blocks that are axioms of the
     system, the others are rules of its type theory that the file states with parameters; operations: the Const blocks that are rules of the
     system and no definitions, each with a title *)
  fun publish_file {system, source, path, source_text, generator, subtitle, about = about_html, articles, title, axioms, operations,
                    notation = N : notation, headings, abbreviations, kind_of, entries} =
    let
      val (rule_text, shown_term) = (rule_text N, #term N [])
      fun statement_text (premises, t) = under N premises (fn scope => #term N scope t)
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
                          if word <> "abbrevPrf" andalso (isSome (HashArray.sub (names, name)) orelse abbreviations name)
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
      (* the rules with their names: (name, (block, section, rule)) *)
      val named = List.concat (List.map
        (fn TypeBlock (b, sections) => List.concat (List.map (fn (s, rs) =>
              ListPair.map (fn (n, r) => (n, (b, s, r))) (D.names (b, s, rs), rs)) sections)
          | ConstBlock (block as (typings, _)) =>
              if is_operation typings then List.map (fn (n, s, r) => (n, (#1 (hd typings), s, r))) (constant_rules block) else []
          | _ => []) blocks)
      (* the comments above the blocks. [WHY] With headings the file is a translation: the comments above its statements speak about the translation. *)
      val written : D.written HashArray.hash = HashArray.hash 1024
      val () = List.app (fn (_, name, w) => HashArray.update (written, name, w)) (D.read (if headings then ["Type", "Const"] else block_words) whole)
      fun written_of name = case HashArray.sub (written, name) of SOME w => w | NONE => raise Fail (source ^ ": the block " ^ name ^ " does not begin a line")
      val declarations : (string * part list) HashArray.hash = HashArray.hash 256
      val () = List.app (fn TypeBlock (b, sections) => HashArray.update (declarations, b, declaration N (b, sections, written_of b)) | _ => ()) blocks
      fun parts_of b = case HashArray.sub (declarations, b) of SOME (_, parts) => parts | NONE => []
      fun remarks name = if isSome (HashArray.sub (declarations, name)) then [] else case HashArray.sub (written, name) of SOME w => #above w | NONE => []

      (* a symbol -> the first rule that gives it a type *)
      val introduced : string HashArray.hash = HashArray.hash 1024
      val () = List.app (fn (name, (_, section, rule as { subject, ... } : Rule)) =>
        case (subject, section) of
            (_, "Computation") => () | (_, "Uniqueness") => ()
          | (Sym (f, _), _) => if isSome (HashArray.sub (introduced, f)) then () else HashArray.update (introduced, f, name)
          | _ => ()) named
      fun entry_of symbol = HashArray.sub (introduced, symbol)
      (* [WHY] The page of a type or a rule lists the proofs that cite it, and a proof names the symbol. *)
      fun cited_entry n = case entry_of n of
          NONE => n
        | SOME rule => (case List.find (fn (name, _) => name = rule) named of
              SOME (_, (b, _, _)) => if isSome (HashArray.sub (declarations, b)) then b else rule | NONE => rule)
      val citations = List.map (fn (user, cited) => (user, List.map cited_entry cited)) (ObtLabels.citations blocks)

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
      fun type_record b num =
        {kind = type_declaration, folder = "types", badge = ("badge-def", "Type declaration"), num = num, name = b,
         fields = (case #1 (valOf (HashArray.sub (declarations, b))) of "" => [] | parameters => [("Parameters", formula_cell parameters)]) @
                  [("Status", assumed), ("Source", in_file)],
         text = #1 (valOf (HashArray.sub (declarations, b)))}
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
      fun parameters premises = if List.null premises then [] else [("Parameters", formula_cell (#1 (declared (premise N) [] premises)))]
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
         text = statement_text (premises, statement)}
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
           text = if proof then statement_text (premises, Option.getOpt (ty, body)) else #definition N (name, premises, body)}
        end
      fun definition_records (AbbrevBlock a) = [abbreviation_record a]
        | definition_records (ConstBlock (typings, computations)) =
            if is_operation typings then [] else List.map (constant_record (List.length typings = 1, computations)) typings
        | definition_records _ = []
      (* the Type and Axm blocks and the operations in the order of the file; neighbours with one title share a section *)
      fun merge ((t, rs) :: (t', rs') :: rest) = if t = t' then merge ((t, rs @ rs') :: rest) else (t, rs) :: merge ((t', rs') :: rest)
        | merge groups = groups
      fun rules_of b = List.map rule_record (List.filter (fn (_, (b', _, _)) => b' = b) named)
      fun rule_records (TypeBlock (b, _)) = SOME (b, [type_record b])
        | rule_records (ConstBlock (typings as (b, _) :: _, _)) = if is_operation typings then SOME (b, rules_of b) else NONE
        | rule_records (AxiomBlock (a as (name, _, _))) = SOME (name, [axiom_record a])
        | rule_records _ = NONE
      fun theorem_records (TheoremBlock (name, st, _)) = [theorem_record (name, [], st)]
        | theorem_records (SchemaBlock (name, premises, st, _)) = [theorem_record (name, premises, st)]
        | theorem_records _ = []

      (* Without headings: the rules, the definitions, the axioms, which may use them, and the theorems. The theorems stand under the headings
         that the file has above them, with the definitions after the last axiom.
         [WHY] One section "Theorems" hid that the file is ordered by subjects, and a definition stood far from the theorems about it. *)
      fun sections_by_kind () =
        let
          val type_sections = merge (List.mapPartial (Option.map (fn (b, rs) => (title b, rs)) o rule_records) blocks)
          val (axiom_sections, rule_sections) = List.partition (fn (t, _) => List.exists (fn a => title a = t) axioms) type_sections
          fun is_assumed (AxiomBlock _) = true
            | is_assumed (ConstBlock (typings as (b, _) :: _, _)) = is_operation typings andalso List.exists (fn a => a = b) axioms
            | is_assumed _ = false
          fun last_assumed ([], _, found) = found
            | last_assumed (b :: bs, i, found) = last_assumed (bs, i + 1, if is_assumed b then i else found)
          val last = last_assumed (blocks, 0, ~1)
          val above = written_headings whole
          fun heading_of block =
            case ObtLabels.declared [block] of
                name :: _ => (case List.find (fn (n, _) => n = name) above of SOME (_, t) => t | NONE => "Theorems")
              | [] => "Theorems"
          val placed = ListPair.zip (upto (List.length blocks), blocks)   (* numbered from 1 *)
          val definitions = List.concat (List.map (fn (i, b) => if i - 1 < last then definition_records b else []) placed)
          val subjects = merge (List.mapPartial (fn (i, b) =>
            case (if i - 1 < last then [] else definition_records b) @ theorem_records b of
                [] => NONE | rs => SOME (heading_of b, rs)) placed)
          (* a subject with the title of a section above continues it *)
          fun add ((t, rs), (t', rs') :: rest) = if t = t' then (t', rs' @ rs) :: rest else (t', rs') :: add ((t, rs), rest)
            | add (new, []) = [new]
        in
          List.map (fn (t, rs) => (1, t, rs))
            (List.foldl add (rule_sections @ (if List.null definitions then [] else [("Definitions", definitions)]) @ axiom_sections) subjects)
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
         also_in = fn name => List.filter (fn s => s <> system) (List.map (#system o #2) (origins_of name)), entry_of = entry_of, entries = entries, signs = fn s => s,
         remarks = remarks, parts = parts_of}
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
                  notation = standard, headings = false, abbreviations = fn _ => false, kind_of = fn _ => NONE, entries = #entries no_extras}
end
end;
