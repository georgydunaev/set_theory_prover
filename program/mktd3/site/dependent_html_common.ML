(**
  set_theory_prover/program/mktd3/site/dependent_html_common.ML
  Rendering shared by the generators of the two dependent-type systems, MKTD3
  (MKTD3_html_generator.ML) and its strict part MKTD2 (MKTD2_html_generator.ML): linked
  Unicode and ASCII terms, record rows, outline rows, the page frame. It writes nothing;
  each generator calls new_stage, writes with write_both and publishes its own stage.

  IMPORTANT POLICY (CAPSLOCK RULE):
    - Formula texts MUST NEVER be changed by AI processes directly!
    - Everything inside `obeliskproofassistant.github.io/generated/` and the system trees
      MKTD1A/, MKTD2/, MKTD3/ is produced exclusively by running `.ML` scripts in
      `set_theory_prover`.
    - All symbols and types inside formulas are made clickable
      ALGORITHMICALLY here, linking to their pedestal declarations and symbol pages.
**)

(* [WHY] ticket local-2026-12-09-standalone-mktd2-generator: the renderers use v2TypeSymbols
   (shared/libs/notation.ML); loading the libraries here makes every generator run in a fresh Poly/ML. *)
use "shared/libs/000_use_all_libs.ML";
use "shared/libs/unicodedefs.ML"; use "shared/libs/system_names.ML"; use "mktd3/pedestal/dependent_syntax.ML";
use "mktd3/pedestal/dependent_substitution.ML";
use "mktd3/pedestal/dependent_reduction.ML";
use "mktd3/pedestal/dependent_definitions.ML";
use "mktd3/pedestal/dependent_eval.ML";
use "mktd3/pedestal/dependent_typechecker.ML";
use "mktd3/library/verified_theorems.ML";
use "shared/html/html_common.ML";
use "shared/html/discouraged_fields.ML";
use "mktd3/theories/term_to_obt.ML";
use "mktd2/mktd2_classification.ML";
use "mktd3/site/mktd3_symbol_references.ML";
(* [WHY] The page of thm_a03 also shows that its proof equals the eta-reduced form (fn A B => fst):
   both forms are checked against its statement, and their equality by refl. These two terms are
   checked here for that page; they are not library records. *)
local
  open DependentSyntax
  val a03Statement = Pi ("A", TProp, Pi ("B", TProp, LibraryBase.Impl (LibraryBase.And (Var "A") (Var "B")) (Var "A")))
  val a03Expanded = Lam ("A", TProp, Lam ("B", TProp, Lam ("p", LibraryBase.And (Var "A") (Var "B"), Fst (Var "p"))))
in
  val a03EtaProgram = Lam ("A", TProp, Lam ("B", TProp, Const "fst"))
  val a03Eta : LibraryBase.TheoremRecord =
    { id = 0, name = "thm_a03_eta", statement = a03Statement, proofProgram = a03EtaProgram }
  val a03EtaEquiv : LibraryBase.TheoremRecord =
    { id = 0, name = "thm_a03_eta_equiv", statement = Id (a03Statement, a03Expanded, a03EtaProgram),
      proofProgram = Refl a03Expanded }
end;
(* [WHY] Each generator publishes its own stage (tools/publish_pages.py owner); new_stage starts one. *)
val stage_dir = ref "";
fun new_stage () = stage_dir := page_export_stage ();
(* The system whose pages are being written (nameMKTD3 or nameMKTD2) and its generator file. *)
val page_system = ref nameMKTD3;
val page_generator = ref "mktd3/site/MKTD3_html_generator.ML";

structure References = MKTD3References;
val index = References.index;
val declaration_page = References.declarationPage;

use "mktd3/site/formula_signs.ML";
val linked_term = FormulaSigns.html o FormulaSigns.formula;

fun pad3 (n: int) : string =
  if n < 10 then "00" ^ Int.toString n
  else if n < 100 then "0" ^ Int.toString n
  else Int.toString n;

(* Typing colons (A:Prop), (x:Class), (p:(A /\ B)) must always be rendered as ':' and never replaced by membership *)
fun wrap_dual_colons s = s;

fun nbg_section_for_id (id: int) =
  if id <= 19 then
    ("nbg-sec-1", "1. Propositional &amp; Constructive Logic (NBG-001&ndash;NBG-019)",
     "Lambda-term proofs of propositional axiom schemas and foundational combinators.")
  else if id <= 30 then
    ("nbg-sec-2", "2. Dependent Quantification &amp; Identity Types (NBG-020&ndash;NBG-030)",
     ("Dependent product (Pi), dependent sum (Sigma), and Martin-L" ^ g_latin_small_o_with_diaeresis ^ ("f identity type theorems in " ^ nameMKTD3 ^ "-theory.")))
  else if id <= 64 then
    ("nbg-sec-3", "3. NBG/MK Set &amp; Class Foundations, Ordinals &amp; Dunaev Pairs (NBG-031&ndash;NBG-064)",
     "Sethood, proper classes, Russell's paradox, ordinals, omega, Dunaev tagged pairs, cardinals, and Tarski universes.")
  else
    ("nbg-sec-4", "4. Extended Set-Theoretic Algebra, Families &amp; Dependent Projections (NBG-065&ndash;NBG-239)",
     "Derived theorems for unions, intersections, singletons, unordered pairs, Sigma/Pi projections, and Dunaev beta-laws.");

(* [WHY] VerifiedTheorems.axiomsUsed collects every Ax*, Plan* and Def* constant of the proof
   term.  Definitions are not axioms, so Def* constants are shown in their own
   "Definitions Used" row/line. *)
fun nbg_axioms_and_defs_used (th: VerifiedTheorems.TheoremRecord) : string list * string list =
  List.partition (fn c => not (String.isPrefix "Def" c)) (VerifiedTheorems.axiomsUsed th);

fun nbg_names_html (empty: string) (xs: string list) : string =
  case xs of
      [] => htSpanA [htAttr "class" "text-muted"] empty
    | _ => String.concatWith ", " (List.map (fn a => htCode (html_escape a)) xs);

fun nbg_names_plain (empty: string) (xs: string list) : string =
  case xs of [] => empty | _ => String.concatWith ", " xs;

fun render_nbg_axioms_used (th: VerifiedTheorems.TheoremRecord) =
  nbg_names_html "(none &mdash; pure &lambda;-term)" (#1 (nbg_axioms_and_defs_used th));

fun render_nbg_axioms_used_plain (th: VerifiedTheorems.TheoremRecord) =
  nbg_names_plain "(none -- pure lambda-term)" (#1 (nbg_axioms_and_defs_used th));

(* the row "Used by" and the page of the most used records; MKTD2 has only its own records *)
local
  fun is_shown name = !page_system <> nameMKTD2 orelse MKTD2Classification.inMKTD2 name
  val citations = List.mapPartial (fn (th : VerifiedTheorems.TheoremRecord) =>
    if VerifiedTheorems.proofKind th = VerifiedTheorems.Derived then SOME (#name th, DependentEval.constsOf (#proofProgram th)) else NONE)
    VerifiedTheorems.allTheorems
  val shown_table = ref (NONE : UsedBy.table option)
  fun uses () = case !shown_table of
      SOME t => t
    | NONE => let val t = UsedBy.table (List.filter (is_shown o #1) citations) in shown_table := SOME t; t end
  fun link name =
    let val shown = htCode (html_escape name)
        fun to href = htAA [htAttr "href" href] shown
    in if List.exists (fn r : VerifiedTheorems.TheoremRecord => #name r = name) (#records index) then to (References.recordPage name)
       else case References.lookup name of SOME d => to (References.declarationHref d) | NONE => shown end
  fun of_kind k = List.mapPartial (fn (th : VerifiedTheorems.TheoremRecord) =>
    if VerifiedTheorems.proofKind th = k andalso is_shown (#name th) then SOME (#name th) else NONE) VerifiedTheorems.allTheorems
  (* the axioms that are no records: they are cited by their names as constants *)
  fun other_axioms () = List.mapPartial (fn (d : References.declaration) =>
    if #kind d = References.Axiom andalso #count (uses ()) (#name d) > 0 then SOME (#name d) else NONE) (#declarationPages index)
in
  fun used_by name = UsedBy.cell (uses ()) link name
  (* the labels "usage discouraged" of the entries of the system *)
  fun labels () = List.filter (fn (name, _) => is_shown name orelse MKTD2Classification.declarationInMKTD2 name) VerifiedTheorems.discouraged
  fun discouraged_fields name = DiscouragedFields.fields (labels ()) "" link name
  fun discouraged_text name = case DiscouragedFields.outline_text (labels ()) name of "" => "" | c => "  " ^ c ^ "\n"
  fun discouraged_html name = case DiscouragedFields.outline_html (labels ()) link name of "" => "" | c => "  " ^ c ^ "\n"
  fun most_used_body () =
    UsedBy.ranking (uses ()) link [("Theorems", of_kind VerifiedTheorems.Derived),
      ("Axioms", of_kind VerifiedTheorems.Axiomatic @ other_axioms ()), ("Definitions", of_kind VerifiedTheorems.Definitional)]
end;

fun render_nbg_defs_used_plain (th: VerifiedTheorems.TheoremRecord) =
  nbg_names_plain "(none)" (#2 (nbg_axioms_and_defs_used th));

fun nbg_kind_badge (th: VerifiedTheorems.TheoremRecord) =
  case VerifiedTheorems.proofKind th of
      VerifiedTheorems.Derived => (("Derived Theorem (" ^ g_greek_small_lamda ^ "-Proof)"), "badge-theorem")
    | VerifiedTheorems.Definitional => ("Conservative Definition", "badge-def")
    | VerifiedTheorems.Axiomatic => ("Irreducible MK/NBG Axiom", "badge-axiom");

(* [WHY] (operator, 2026-12-21) A symbol that a .mktd3 file defines is shown with the equation the file writes:
   the names of its parameters and of the abbreviations are kept, and each abbreviation used is defined under it
   ("where aleph_step := ..."), so that the equation is short and still nothing is used without a definition in
   sight. written_equations gives the equation of the symbol, then those of the abbreviations; NONE for a symbol
   defined in the pedestal.
   A theorem is shown in the same way (#8536): written_statement gives its statement as the file writes it, then the
   equations of the abbreviations. Unfolded, many statements were too long to be read. *)
local
  open DependentSyntax
  val entries = List.map #2 (PedestalTermReader.sourceEntries TheorySource.library)
  val allAbbreviations = PedestalTermReader.abbreviationsOf TheorySource.library
  val notations = List.filter (fn (n, _, _) => List.exists (fn m => m = n) PedestalTermReader.notations)
                    allAbbreviations
  val abbreviations = List.mapPartial
    (fn PedestalTermReader.SourceAbbrev { name, params, term, ... } => SOME (name, params, term) | _ => NONE) entries
  fun body params term =
    let fun peel [] t = t
          | peel (_ :: ps) (Lam (_, _, b)) = peel ps b
          | peel _ _ = raise Fail "written_equations: malformed parameters"
    in peel params (PedestalTermReader.expand TheorySource.library notations term) end
  fun applied name params = List.foldl (fn (x, f) => App (f, Var x)) (Const name) params
  (* the abbreviations used by the terms todo, each once, an abbreviation before those it uses *)
  fun used found [] = List.rev found
    | used found (t :: todo) =
        let
          val new = List.foldl (fn (c, acc) =>
              if List.exists (fn (n, _) => n = c) (acc @ found) then acc
              else case List.find (fn (n, _, _) => n = c) abbreviations of
                       SOME (_, params, term) => acc @ [(c, (applied c params, body params term))]
                     | NONE => acc) [] (DependentEval.constsOf t)
        in used (List.rev new @ found) (todo @ List.map (#2 o #2) new) end
in
  fun written_equations name : (Term * Term) list option =
    case List.mapPartial (fn PedestalTermReader.SourceDefinition d => if #name d = name then SOME d else NONE | _ => NONE) entries of
      [] => NONE
    | { form, params, term, ... } :: _ =>
        let
          val right = body params term
          fun member z k = App (App (Const "In", z), applied name (List.take (params, List.length params - k)))
          fun param k = Var (List.nth (params, List.length params - k))
          val left = case form of
              PedestalTermReader.Equation => applied name params
            | PedestalTermReader.ByMembers => member (param 1) 1
            | PedestalTermReader.ByPairs => member (App (App (Const "DOPair", param 2), param 1)) 2
        in SOME ((left, right) :: List.map #2 (used [] [right])) end

  val statements = List.mapPartial
    (fn PedestalTermReader.SourceTheorem { name, statement, ... } => SOME (name, statement) | _ => NONE) entries
  (* [WHY] A statement that is not the one of the file, unfolded, is shown as it was checked. *)
  fun written_statement (name, st) : Term * (Term * Term) list =
    case List.find (fn (n, _) => n = name) statements of
      NONE => (st, [])
    | SOME (_, source) =>
        if not (DependentSubstitution.alphaEq (PedestalTermReader.expand TheorySource.library allAbbreviations source) st) then (st, [])
        else let val shown = body [] source in (shown, List.map #2 (used [] [shown])) end
end;

fun render_nbg_row_with in_systems_row (th: VerifiedTheorems.TheoremRecord) =
  let
    val id = #id th
    val num_str = "NBG-" ^ pad3 id
    val name = #name th
    val stmt = #statement th
    val prog = #proofProgram th
    val (kind_label, b_class) = nbg_kind_badge th
    val ver_status =
      case VerifiedTheorems.verifyTheorem th of
          VerifiedTheorems.Verified _ =>
            (if name = "thm_a03" then
               case (VerifiedTheorems.verifyTheorem a03Eta,
                     VerifiedTheorems.verifyTheorem a03EtaEquiv) of
                   (VerifiedTheorems.Verified _, VerifiedTheorems.Verified _) =>
                     SOME (htSpanA [htAttr "class" "ansi-bold-green"] ("Type-checked in both forms, expanded &amp; " ^ g_greek_small_eta ^ "-reduced; they are equal by refl"))
                 | _ => SOME (htSpanA [htAttr "class" "ansi-bold-red"] ("FAILED: thm_a03 eta equivalence check"))
             else NONE)   (* the usual case: the glossary says it once (@ mktd3/record-page) *)
        | VerifiedTheorems.VerificationFailed {error, ...} => SOME (htSpanA [htAttr "class" "ansi-bold-red"] ("FAILED: " ^ html_escape error))
    fun row_unless_usual _ NONE = ""
      | row_unless_usual label (SOME cell) =
          htTr (htThA [htAttr "class" "field-name"] label ^ htTdA [htAttr "class" "field-value proof-cell"] cell) ^ "\n            "
    val defs_used = #2 (nbg_axioms_and_defs_used th)
    val program = if name = "thm_a03"
      then FormulaSigns.Group [FormulaSigns.formula prog, FormulaSigns.plain " ", FormulaSigns.identical, FormulaSigns.plain " ", FormulaSigns.formula a03EtaProgram]
      else FormulaSigns.formula prog
    val (written, abbreviations) = written_statement (name, stmt)
    (* the statement as the file writes it, then one line for each abbreviation *)
    val first = FormulaSigns.both_forms (FormulaSigns.formula written)
    val others = List.map (fn (l, r) => (FormulaSigns.both_forms (FormulaSigns.formula l), FormulaSigns.both_forms (FormulaSigns.formula r))) abbreviations
    fun lines form = form first ^ String.concat (List.map (fn (l, r) => htBr ^ "where " ^ form l ^ " := " ^ form r) others)
    val (stmt_html, stmt_ansii_html) = (lines #unicode, lines #ascii)
    val {unicode = prog_html, ascii = prog_ansii_html} = FormulaSigns.both_forms program
    val raw_ast = html_escape (DependentSyntax.termToString stmt)
    val badge0 = (htSpanA [htAttr "class" "metalevel-badge", htAttr "title" "Metalevel 1: a proposition or type as written (an expression)"] "1")
  in
    "      " ^ htTrA [htAttr "id" (name), htAttr "class" "external-row"] ("\n        " ^ htTdA [htAttr "class" "external-entity"] ("\n          " ^ htTableA [htAttr "class" "internal-entity-table"] ("\n            " ^ htTbody ("\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Num" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-num-cell"] (htAA [htAttr "href" ("#" ^ name), htAttr "class" "num-anchor"] num_str) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Identifier" ^ "\n              " ^ htTdA [htAttr "class" "field-value entry-title-cell"] (htCode (html_escape name)) ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] "Classification" ^ "\n              " ^ htTdA [htAttr "class" "field-value"] (htSpanA [htAttr "class" ("badge " ^ b_class)] kind_label) ^ "\n            ") ^ "\n            " ^ in_systems_row ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Statement (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode"] (badge0 ^ stmt_html) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Statement (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii"] (badge0 ^ htCode stmt_ansii_html) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Proof Program (Unicode)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-unicode"] (badge0 ^ prog_html) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Proof Program (ASCII)") ^ "\n              " ^ htTdA [htAttr "class" "field-value formula-cell"] ("\n                " ^ htDivA [htAttr "class" "formula-ansii"] (badge0 ^ htCode prog_ansii_html) ^ "\n              ") ^ "\n            ") ^ "\n            " ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("SML Pedestal AST") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (htCode raw_ast) ^ "\n            ") ^ "\n            " ^ row_unless_usual "Verification" ver_status ^ htTr ("\n              " ^ htThA [htAttr "class" "field-name"] ("Axioms Used") ^ "\n              " ^ htTdA [htAttr "class" "field-value proof-cell"] (render_nbg_axioms_used th) ^ "\n            ") ^ "\n            " ^ row_unless_usual "Definitions Used" (if null defs_used then NONE else SOME (nbg_names_html "" defs_used)) ^
    String.concat (List.map (fn (label, cell) => row_unless_usual label (SOME cell)) (discouraged_fields name)) ^ htTr (htThA [htAttr "class" "field-name"] UsedBy.label ^ htTdA [htAttr "class" "field-value"] (used_by name)) ^ "\n            ") ^ "\n          ") ^ "\n        ") ^ "\n      ") ^ "\n"
  end;

fun render_nbg_sections grouped =
  let
    fun render_one (sec_id, sec_title, sec_desc, rows) =
      "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" sec_id] ("\n    " ^ htDivA [htAttr "class" "section-header"] ("\n      " ^ htH2 sec_title ^ "\n      " ^ htPA [htAttr "class" "section-desc"] sec_desc ^ "\n    ") ^ "\n    " ^ htDivA [htAttr "class" "table-container"] ("\n      " ^ htTableA [htAttr "class" "section-external-table"] ("\n        " ^ htThead ("\n          " ^ htTr ("\n            " ^ htThA [htAttr "class" "col-entity"] ("Record details") ^ "\n          ") ^ "\n        ") ^ "\n        " ^ htTbody ("\n" ^ String.concat rows ^ "        ") ^ "\n      ") ^ "\n    ") ^ "\n  ") ^ "\n"
  in
    String.concat (List.map render_one grouped)
  end;

(* [WHY] #8114: the one axiom list of MKTD1A and MKTD3 on the website, generated from the tables in
   verified_theorems.ML (mktd1AxiomRules, mktdAxiomTable, mktd3PostulateTable); the same data as docs/generated/MKTD3_AXIOM_FOOTPRINT.txt. *)
fun render_axiom_table_section () =
  let
    fun row cells = "        " ^ htTr (String.concat (List.map (fn c => htTd c) cells)) ^ "\n"
    fun head cells = htThead (htTr (String.concat (List.map (fn c => htTh c) cells)))
    fun table hd rows =
      htDivA [htAttr "class" "table-container"]
        (htTableA [htAttr "class" "section-external-table"] (head hd ^ htTbody ("\n" ^ String.concat rows)))
    val t1 = table [(nameMKTD1A ^ " pedestal axiom rule"), (nameMKTD3 ^ " counterpart")]
      (List.map (fn (r, c) => row [htCode r, html_escape c]) VerifiedTheorems.mktd1AxiomRules)
    val t2 = table [(nameMKTD3 ^ " postulate"), (nameMKTD1A ^ " entry"), "Relation"]
      (List.map (fn (n, m1, note) => row [htCode n, html_escape m1, html_escape note]) VerifiedTheorems.mktdAxiomTable)
    val t3 = table [(nameMKTD3 ^ " postulate"), "Kind", "Note"]
      (List.map (fn (n, k, note) => row [htCode n, html_escape k, html_escape note]) VerifiedTheorems.mktd3PostulateTable)
  in
    "  " ^ htSectionA [htAttr "class" "entries-section", htAttr "id" "axiom-table"]
      ("\n    " ^ htDivA [htAttr "class" "section-header"]
         (htH2 ("One axiom list for " ^ nameMKTD1A ^ " and " ^ nameMKTD3) ^
          htPA [htAttr "class" "section-desc"]
            (("Every primitive axiom rule of the " ^ nameMKTD1A ^ " pedestal with its " ^ nameMKTD3 ^ " counterpart; the class-theory axioms postulated in " ^ nameMKTD3 ^ "; and every other " ^ nameMKTD3 ^ " postulate with its kind. A theorem of kind ") ^ htCode "theorem" ^ (" is a theorem of " ^ nameMKTD1A ^ " that " ^ nameMKTD3 ^ " assumes until it is derived there. The program refuses to load with an unclassified postulate, and the gate fails on an " ^ nameMKTD1A ^ " pedestal axiom without a row."))) ^
       "\n    " ^ t1 ^ "\n    " ^ t2 ^ "\n    " ^ t3 ^ "\n  ") ^ "\n"
  end

fun thm_to_json (th: VerifiedTheorems.TheoremRecord) =
  let
    val id = #id th
    val num_str = "NBG-" ^ pad3 id
    val name = #name th
    val stmt_uni = term_to_unicode (#statement th)
    val prog_uni =
      if name = "thm_a03" then
        term_to_unicode (#proofProgram th) ^ (" " ^ g_identical_to ^ " ") ^ term_to_unicode a03EtaProgram
      else
        term_to_unicode (#proofProgram th)
    val kind_str = VerifiedTheorems.proofKindName (VerifiedTheorems.proofKind th)
    val axms_json =
      "[" ^ String.concatWith ", " (List.map (fn a => "\"" ^ json_escape a ^ "\"") (VerifiedTheorems.axiomsUsed th)) ^ "]"
  in
    "    {\n" ^
    "      \"id\": " ^ Int.toString id ^ ",\n" ^
    "      \"num\": \"" ^ json_escape num_str ^ "\",\n" ^
    "      \"name\": \"" ^ json_escape name ^ "\",\n" ^
    "      \"kind\": \"" ^ json_escape kind_str ^ "\",\n" ^
    "      \"checker\": \"DependentTypeChecker.check\",\n" ^
    "      \"statement_unicode\": \"" ^ json_escape stmt_uni ^ "\",\n" ^
    "      \"proof_unicode\": \"" ^ json_escape prog_uni ^ "\",\n" ^
    "      \"axioms_used\": " ^ axms_json ^ ",\n" ^
    "      \"statement_ast\": \"" ^ json_escape (DependentSyntax.termToString (#statement th)) ^ "\"\n" ^
    "    }"
  end;

fun thm_to_markdown (th: VerifiedTheorems.TheoremRecord) =
  let
    val id = #id th
    val num_str = "NBG-" ^ pad3 id
    val name = #name th
    val stmt_uni = term_to_unicode (#statement th)
    val stmt_ansii = term_to_ansii (#statement th)
    val prog_uni =
      if name = "thm_a03" then
        term_to_unicode (#proofProgram th) ^ (" " ^ g_identical_to ^ " ") ^ term_to_unicode a03EtaProgram
      else
        term_to_unicode (#proofProgram th)
    val kind_str = VerifiedTheorems.proofKindName (VerifiedTheorems.proofKind th)
  in
    "### " ^ num_str ^ " `" ^ name ^ "` (" ^ kind_str ^ ")\n\n" ^
    "- **Identifier:** `" ^ name ^ "` (`" ^ num_str ^ "`, kind: `" ^ kind_str ^ "`)\n" ^
    "- **Statement (Unicode):** `" ^ stmt_uni ^ "`\n" ^
    "- **Statement (ASCII):** `" ^ stmt_ansii ^ "`\n" ^
    "- **Proof Term:** `" ^ prog_uni ^ "`\n" ^
    "- **Axioms Used:** `" ^ render_nbg_axioms_used_plain th ^ "`\n" ^
    "- **Definitions Used:** `" ^ render_nbg_defs_used_plain th ^ "`\n\n"
  end;

fun thm_to_plain_text (th: VerifiedTheorems.TheoremRecord) =
  let
    val id = #id th
    val num_str = "NBG-" ^ pad3 id
    val name = #name th
    val stmt_uni = term_to_unicode (#statement th)
    val prog_uni =
      if name = "thm_a03" then
        term_to_unicode (#proofProgram th) ^ (" " ^ g_identical_to ^ " ") ^ term_to_unicode a03EtaProgram
      else
        term_to_unicode (#proofProgram th)
    val kind_str = VerifiedTheorems.proofKindName (VerifiedTheorems.proofKind th)
  in
    "[" ^ num_str ^ " / " ^ name ^ "] (" ^ kind_str ^ ")\n" ^
    "  Name:        " ^ name ^ "\n" ^
    "  Statement:   " ^ stmt_uni ^ "\n" ^
    "  Proof Term:  " ^ prog_uni ^ "\n" ^
    "  Axioms Used: " ^ render_nbg_axioms_used_plain th ^ "\n" ^
    "  Definitions Used: " ^ render_nbg_defs_used_plain th ^ "\n\n"
  end;


(* ---------------- MKTD3 outline ----------------
   [WHY] Companion of the MKTD1A outline (MKTD1A_html_generator.ML, MKTD1A_outline.html): one compact list in the
   look of the old terminal demo. Rows: every record of allTheorems (number, kind, name, statement),
   then every postulate of globalTheoremContext (P.n, kind from its classification, name, type).
   MKTD3 rules carry no side conditions; the last column names the postulate's classification. *)
fun outline2_pad (n: int) (s: string) : string =
  if String.size s >= n then s ^ " " else s ^ CharVector.tabulate (n - String.size s, fn _ => #" ");


(* the colour class and rank of a kind are those of its first word ("Thm Schema": Thm) *)
fun outline2_base_kind kind = case String.tokens Char.isSpace kind of k :: _ => k | [] => kind;

fun outline2_rows () =
  let
    fun recRow (th: VerifiedTheorems.TheoremRecord) =
      let
        val kind =
          case VerifiedTheorems.proofKind th of
              VerifiedTheorems.Derived => "Thm"
            | VerifiedTheorems.Definitional => "Def"
            | VerifiedTheorems.Axiomatic => "Axm"
        (* [WHY] A record with type or symbol parameters is a schema of
           MKTD2, shown as "Thm Schema", "Axm Schema", ... on the MKTD2 pages only: in MKTD3 the
           parameters are ordinary bound variables of the statement. *)
        val shown = if !References.strictPages andalso MKTD2Classification.isSchema (#name th)
                    then kind ^ " " ^ schemaWord else kind
      in
        ("NBG-" ^ pad3 (#id th), shown, #name th, #statement th,
         References.recordPage (#name th), if kind <> "Thm" then "" else
           case List.filter (fn n => VerifiedTheorems.postulateClass n = SOME "theorem")
                            (VerifiedTheorems.axiomsUsed th) of
             [] => ""
           | names => "the proof assumes " ^ String.concatWith ", " names)
      end
    fun postRow (d: References.declaration) =
      let
        (* [WHY] a constant whose type is a sort declares a type (Class, Nat, True, ...): kind
           Typ, the outline's first section *)
        fun isSort (DependentSyntax.Universe _) = true
          | isSort (DependentSyntax.SmallUniverse _) = true
          | isSort DependentSyntax.TProp = true
          | isSort (DependentSyntax.Pi (_, _, b)) = family b
          | isSort _ = false
        (* a type family such as ListW : LargeType_0 -> LargeType_0 is a type too; a predicate (codomain Prop) stays a constant *)
        and family (DependentSyntax.Universe _) = true
          | family (DependentSyntax.SmallUniverse _) = true
          | family (DependentSyntax.Pi (_, _, b)) = family b
          | family _ = false
        val kind = case #kind d of
                     References.Constant => if isSort (#statement d) then "Typ" else symbolWord
                   | References.Former => "Typ"
                   | References.Postulate => "Pst" | _ => "Axm"
        (* the reason a symbol has no definition (LibraryBase.primitiveSymbols) is a comment beside it *)
        val note = case List.find (fn (n, _) => n = #name d) LibraryBase.primitiveSymbols of
                       NONE => #note d
                     | SOME (_, why) => if #note d = "" then why else #note d ^ "; " ^ why
      in (#number d, kind, #name d, #statement d, References.declarationHref d, note) end
  in
    map recRow (#records index) @ map postRow (#declarations index)
  end;

(* [WHY] (operator, 2026-12-20) A symbol the pedestal defines (DependentEval.definitionTable) is
   defined in the outline and its PDF, not only on its symbol page: the outline prints the defining
   equation "Aleph(A) := ..." under the symbol's row, so that no symbol is used without a definition
   in sight. registered_equation gives (left side, right side) of that equation; the symbol page
   (registered_definition) shows the same equation (shown_equations). *)
fun registered_equation name : (DependentSyntax.Term * DependentSyntax.Term) option =
  let
    open DependentEval
    fun apply args = List.foldl (fn (a, f) => App (f, Var a)) (Const name) args
    fun numbered args = ListPair.zip (List.tabulate (List.length args, fn i => "%" ^ Int.toString (i + 1)), args)
    fun inst body binds = instantiate body (List.map (fn (p, a) => (p, Var a)) binds)
    val args = fn n => List.take (["A", "B", "C"], n)
    fun member x c = App (App (Const "In", x), c)
    fun equation d =
      case d of
        DefPred (_, n, body) => (apply (args n), inst body (numbered (args n)))
      | DefOperator (_, n, body) => (apply (args n), inst body (numbered (args n)))
      | DefType (_, tys, body) => let val a = args (List.length tys) in (apply a, inst body (numbered a)) end
      | DefClass (_, body) => (Const name, body)
      | DefTerm (_, _, body) => (Const name, body)
      | DefMember (_, n, body) => (member (Var "z") (apply (args n)), inst body (("%0", "z") :: numbered (args n)))
      | DefMemberTyped (_, tys, body) =>
          let val a = List.take (["P", "Q", "R"], List.length tys)
          in (member (Var "z") (apply a), inst body (("%0", "z") :: numbered a)) end
      | DefPairMember (_, n, body) =>
          (member (App (App (Const "DOPair", Var "x"), Var "y")) (apply (args n)),
           inst body ([("%x", "x"), ("%y", "y")] @ numbered (args n)))
  in
    Option.map equation (List.find (fn d => definitionHead d = name) (definitionTable ()))
  end;

(* the equations shown for a defined symbol: the first is its own *)
fun shown_equations name : (DependentSyntax.Term * DependentSyntax.Term) list =
  case written_equations name of
    SOME es => es
  | NONE => (case registered_equation name of SOME e => [e] | NONE => []);

(* [WHY] A symbol row declares the symbol with its type ("Symb In :
   Class → Class → Prop"); its notation follows as a separate "Notation" row; the note of
   a row is a comment ("# ..."). The notation is not written by hand: it is the printer's output
   for the symbol applied to variables, shown only when it differs from plain application: first its form
   (notation_form_of), then an example. *)
fun outline2_notation name ty =
  let
    fun arity (DependentSyntax.Pi (_, _, b)) = 1 + arity b
      | arity _ = 0
    val vars = ["x", "y", "z", "u", "v", "w"]
    val n = arity ty
  in
    if n = 0 orelse n > List.length vars then NONE
    else
      let
        val args = List.take (vars, n)
        val t = List.foldl (fn (v, f) => DependentSyntax.App (f, DependentSyntax.Var v))
                           (DependentSyntax.Const name) args
        val plain = String.concatWith " " (name :: args)
        val shown = term_to_unicode t
      in if shown = plain orelse shown = "(" ^ plain ^ ")" then NONE else SOME (t, notation_form (notation_form_of args shown)) end
  end;

fun equation_plain word (l, r) = "  " ^ outline2_pad 4 word ^ term_to_unicode l ^ " := " ^ term_to_unicode r ^ "\n";
fun outline2_plain rows : string =
  String.concat (List.map (fn (_, kind, name, st, _, note) =>
    outline2_pad 4 kind ^ name ^
    (if kind = symbolWord then " : " ^ term_to_unicode st else "") ^
    (if note = "" then "" else "   " ^ outline_comment_text note) ^ "\n" ^
    (if kind = symbolWord then
       (case outline2_notation name st of
          NONE => ""
        | SOME (t, form) => "  " ^ outline2_pad 4 notationWord ^ name ^ " " ^ form ^ "   " ^
                            outline_comment_text (term_to_unicode t) ^ "\n") ^
       (case shown_equations name of
          [] => ""
        | e :: others =>
            equation_plain "Def" e ^ String.concat (List.map (equation_plain "where") others))
     else let val (shown, abbreviations) = written_statement (name, st)
          in "  " ^ term_to_unicode shown ^ "\n" ^ String.concat (List.map (equation_plain "where") abbreviations) end) ^
    discouraged_text name) rows);

(* The symbol a definitional statement defines, after its Pi binders: the head S of
   Iff (S ...) _, Iff (In z (S ...)) _ (by its members), Iff (Id Class X (S ...)) _ (X bound) or
   Id _ (S ...) _ (outline_prepare links a symbol row's name to its definition). *)
fun outline2_defined_symbol (st : DependentSyntax.Term) : string option =
  let
    open DependentSyntax
    fun body (Pi (_, _, b)) = body b
      | body t = t
    fun head (App (f, _)) = head f
      | head (Const c) = SOME c
      | head _ = NONE
    fun defined (App (App (Const "In", _), t)) = head t
      | defined (Id (_, Var _, r)) = head r
      | defined l = head l
  in
    case body st of
        App (App (Const "Iff", l), _) => defined l
      | Id (_, l, _) => head l
      | _ => NONE
  end;

(* (symbol, definition) for the definitional records of the library *)
val outline2_definitions_cache : (string * string) list option ref = ref NONE;
fun outline2_definitions () =
  case !outline2_definitions_cache of
      SOME ds => ds
    | NONE =>
        let val ds = List.mapPartial (fn (th : VerifiedTheorems.TheoremRecord) =>
                       if VerifiedTheorems.proofKind th = VerifiedTheorems.Definitional
                       then Option.map (fn c => (c, #name th)) (outline2_defined_symbol (#statement th)) else NONE)
                       VerifiedTheorems.allTheorems
        in outline2_definitions_cache := SOME ds; ds end;

(* [WHY] (operator, 2026-12-20) No symbol is used without a definition: a symbol row needs a
   defining equation in the pedestal's table (registered_equation), a definitional record
   (outline2_definitions) or an entry with its reason in LibraryBase.primitiveSymbols; an entry
   there that has a definition after all is stale. The outline is not written otherwise. *)
fun outline2_check_defined rows =
  let
    val recorded = List.map #1 (outline2_definitions ())
    fun defined name = Option.isSome (registered_equation name) orelse List.exists (fn d => d = name) recorded
    fun listed name = List.exists (fn (p, _) => p = name) LibraryBase.primitiveSymbols
    val symbols = List.mapPartial (fn (_, kind, name, _, _, _) => if kind = symbolWord then SOME name else NONE) rows
    val undefined = List.filter (fn n => not (defined n) andalso not (listed n)) symbols
    val stale = List.filter defined (List.map #1 LibraryBase.primitiveSymbols)
  in
    case (undefined, stale) of
      ([], []) => ()
    | _ => raise Fail ("outline: symbols without a definition and not in LibraryBase.primitiveSymbols: [" ^
                       String.concatWith ", " undefined ^ "]; listed there but defined: [" ^
                       String.concatWith ", " stale ^ "]")
  end;

fun equation_html word (l, r) = htSpanA [htAttr "class" "ol-kind ol-Def"] (outline2_pad 4 word) ^
  linked_term l ^ " := " ^ linked_term r ^ "\n";
fun outline2_html rows : string =
  String.concat (List.map (fn (_, kind, name, st, href, note) =>
    htSpanA [htAttr "class" ("ol-kind ol-" ^ outline2_base_kind kind)] (outline2_pad 4 kind) ^
    htAA [htAttr "class" "ol-name", htAttr "href" href] (html_escape name) ^
    (if kind = symbolWord then " : " ^ linked_term st else "") ^
    (if note = "" then "" else "   " ^ outline_comment_html note) ^ "\n" ^
    (if kind = symbolWord then
       (case outline2_notation name st of
          NONE => ""
        | SOME (t, form) => htSpanA [htAttr "class" "ol-kind ol-Notation"] (outline2_pad 4 notationWord) ^
                    html_escape (name ^ " " ^ form) ^ "   " ^ linked_term t ^ "\n") ^
       (case shown_equations name of
          [] => ""
        | e :: others =>
            equation_html "Def" e ^ String.concat (List.map (equation_html "  where") others))
     else let val (shown, abbreviations) = written_statement (name, st)
          in "  " ^ linked_term shown ^ "\n" ^
             String.concat (List.map (equation_html "  where") abbreviations) end) ^
    discouraged_html name ^
          (if outline2_base_kind kind = "Thm" then outline_proof_line (References.proofPage name) else "")) rows);

(* [WHY] The navigation of a page names the pages of its own system first (#8231: MKTD2 pages had
   MKTD3's index and JSON), then the other systems (html_common.ML: other_systems_nav). Symbols are MKTD3's for both systems (one pedestal signature). *)
fun page_nav () =
  [("../index.html", "Obelisk Portal")] @
  (if !page_system = nameMKTD2 then
     [(outline_mktd2_stem ^ ".html", nameMKTD2 ^ " Outline"), (mktd2_entries_page, nameMKTD2 ^ " entries"),
      (system_index_page nameMKTD2, nameMKTD2 ^ " index"), (mktd2_library_stem ^ ".json", nameMKTD2 ^ " JSON")]
   else
     [(outline_mktd3_stem ^ ".html", nameMKTD3 ^ " Outline"), (mktd3_library_stem ^ ".html", nameMKTD3 ^ " library"),
      (system_index_page nameMKTD3, nameMKTD3 ^ " index"), (mktd3_library_stem ^ ".json", nameMKTD3 ^ " JSON")]) @
  other_systems_nav (!page_system) @
  [(References.symbolPage "index", "Symbol &amp; Type Index")];

fun page_frame (title_str, header, body_html) =
  htCommentOpen ^ " AUTO-GENERATED FILE -- DO NOT EDIT DIRECTLY BY AI OR HAND.\n     Source files: set_theory_prover/program/mktd3/pedestal/,\n                   set_theory_prover/program/mktd3/library/verified_theorems.ML\n     Generator:    set_theory_prover/program/" ^ !page_generator ^ "\n     Regenerate:   cd /botworkspace/set_theory_prover/program && poly -q --use " ^ !page_generator ^ "\n" ^ htCommentClose ^ "\n" ^ htDoctype ^ "\n" ^ htHtmlA [htAttr "lang" "en"] ("\n" ^ htHead ("\n  " ^ htMetaA [htAttr "charset" "UTF-8"] ^ "\n  " ^ htMetaA [htAttr "name" "viewport", htAttr "content" "width=device-width, initial-scale=1.0"] ^ "\n  " ^ htTitle title_str ^ "\n  " ^ pages_css_link "" ^ "\n  " ^ formula_display_assets "" ^ "\n") ^ "\n" ^ htBody ("\n  " ^ header ^ htMain ("\n" ^ body_html ^ "  ") ^ "\n") ^ "\n") ^ "\n";
fun make_page (title_str, sub_str, body_html) =
  page_frame (title_str,
    htHeader ("\n    " ^ htDivA [htAttr "class" "header-inner"] ("\n      " ^ page_provenance_html {generator = "set_theory_prover/program/" ^ !page_generator, sources_html = htCode "mktd3/library/verified_theorems.ML", rel_root = "", changelog = false} ^ "\n      " ^ htNavA [htAttr "class" "nav-bar"] (String.concat (map (fn (href, label) => "\n        " ^ htAA [htAttr "class" (if href = "../index.html" then "nav-link obelisk-portal-link" else "nav-link"), htAttr "href" href] label) (page_nav ())) ^ "\n      ") ^ "\n      " ^ htH1 title_str ^ "\n      " ^ htPA [htAttr "class" "subtitle"] ((!page_system ^ " &middot; ") ^ sub_str) ^ "\n    ") ^ "\n  ") ^ "\n  ",
    body_html);
(* [WHY] The page of one record, declaration or proof has no header (operator, 2026-12-24): the navigation of an
   index page is more text than the entity itself. Its title is only the title of the browser tab. *)
fun entity_page (title_str, body_html) = page_frame (title_str, "", body_html);

(* [WHY] symbol_systems.ML marks every page of the shared pedestal as MKTD3 (theory_html); a page
   of MKTD2 is marked as MKTD2 so that it gets its own colours. *)
fun write_both rel_path content =
  write_file (!stage_dir ^ "/" ^ rel_path)
    (if String.isSuffix ".html" rel_path then
       str_replace ("data-theory=\"" ^ nameMKTD3 ^ "\"") ("data-theory=\"" ^ !page_system ^ "\"")
         (theory_html InMKTD3 false content)
     else content);

(* [WHY] The library as one .mktd3 file, the "mktd3" download of the outlines: each line
   use "f.mktd3"; is replaced by the file f (its own use lines first), a file at most once, under one
   "theory MKTD3;" line. The line "# ---- f ----" stands right before the lines of f itself, after the
   files f uses, so that the file begins with the first definitions. MKTD3_html_generator.ML reads the
   result back and compares it with the checked records. *)
fun nbg_bundle (path : string) : string =
  let
    val dir = OS.Path.dir path
    val seen = ref ([] : string list)
    fun lines file =
      let val ins = TextIO.openIn (OS.Path.concat (dir, file))
          val text = TextIO.inputAll ins before TextIO.closeIn ins
      in String.fields (fn c => c = #"\n") text end
    fun used line =
      case String.tokens (fn c => c = #"\"") line of
          [u, f, ";"] => if String.isPrefix "use" (String.concat (String.tokens Char.isSpace u)) andalso
                            String.isSuffix ".mktd3" f then SOME f else NONE
        | _ => NONE
    fun file f =
      if List.exists (fn g => g = f) (!seen) then []
      else
        let val _ = seen := f :: !seen
            val ls = lines f
            val uses = List.concat (List.map file (List.mapPartial used ls))
        in uses @ ["# ---- " ^ f ^ " ----"] @ List.filter (not o Option.isSome o used) ls end
    val header = "theory MKTD3;\n# The MKTD3 library in one file, with every proof; MKTD3.obt is the same as a theory file,\n" ^
                 "# MKTD3_outline.txt the outline without proofs."
    fun theoryLine l = String.concat (String.tokens Char.isSpace l) = "theoryMKTD3;"
  in String.concatWith "\n" (header :: List.filter (not o theoryLine) (file (OS.Path.file path))) end;

(* [WHY] #8233: the page of a pedestal declaration (postulate or axiom), written by the generator of
   each system that contains it (MKTD3: all; MKTD2: the strict ones), at
   References.declarationHref. Moved here from MKTD3_html_generator.ML. *)
fun formula prefix t =
  let val {unicode, ascii} = FormulaSigns.both_forms (FormulaSigns.formula t)
  in htDivA [htAttr "class" "formula-unicode"] (html_escape prefix ^ unicode) ^
     htDivA [htAttr "class" "formula-ansii"] (htCode (html_escape prefix ^ ascii)) end
fun declaration name ty = htH2 "Pedestal declaration" ^ formula (name ^ " : ") ty
fun definition NONE = ""
  | definition (SOME (th: VerifiedTheorems.TheoremRecord)) =
      htH2 "Definition" ^ formula "" (#statement th) ^
      htP (htAA [htAttr "href" (References.recordPage (#name th))] (#name th ^ " (checked proof)"))
(* The defining equation of a constant without a recorded definition. *)
fun registered_definition name =
    case shown_equations name of
      [] => ""
    | e :: others =>
        let fun shown (l, r) =
              let val (left, right) = (FormulaSigns.both_forms (FormulaSigns.formula l), FormulaSigns.both_forms (FormulaSigns.formula r))
              in htDivA [htAttr "class" "formula-unicode"] (#unicode left ^ " := " ^ #unicode right) ^
                 htDivA [htAttr "class" "formula-ansii"] (htCode (#ascii left ^ " := " ^ #ascii right)) end
        in htH2 "Definition" ^ shown e ^
           (if null others then "" else htP "where" ^ String.concat (List.map shown others)) end;
fun evidence links =
  let fun link (id, label) = htAA [htAttr "href" (References.recordPage id)] label
  in case map link links of [] => "" | [one] => htP one | many => htUl (String.concat (map htLi many)) end
(* The field "In Systems" (shared_theorems.ML) of a record or pedestal declaration under the current
   system. A theorem or axiom that the table does not list is still shared when it is a record of
   MKTD2: MKTD3 has every record of MKTD2. *)
fun in_systems_cell name =
  systems_cell ""
    (case same_statement (!page_system) name of
         [] => if MKTD2Classification.inMKTD2 name then [(nameMKTD2, name), (nameMKTD3, name)] else []
       | present => present);
(* A pedestal axiom is listed under its declaration (pedestal__x) or under its record (x). *)
fun declaration_systems (d: References.declaration) =
  if #kind d <> References.Axiom then ""
  else
    let val name = #name d
        val declared = "pedestal__" ^ name
    in case in_systems_cell (if null (same_statement (!page_system) declared) then name else declared) of
           NONE => ""
         | SOME cell => htP (in_systems_label ^ ": " ^ cell) end
fun write_declaration (d: References.declaration) =
  let val body = htSectionA [htAttr "class" "entries-section"]
        ((if #explanation d = "" then "" else htP (html_escape (#explanation d))) ^ declaration_systems d ^ declaration (#name d) (#statement d) ^
         (if Option.isSome (#definition d) then definition (#definition d) else registered_definition (#name d)) ^
         String.concat (List.map (fn (label, cell) => htP (label ^ ": " ^ cell)) (discouraged_fields (#name d))) ^ evidence (#related d))
  in write_both (References.declarationHref d) (entity_page (html_escape (#title d), body)) end

(* The page of one record and, for a derived record, the page of its checked proof, under the
   current system (References.strictPages). *)
(* The proof term in the notation of theory files, with links from the names of records and constants.
   NONE: it uses a type whose rules are not written in this notation (term_to_obt.ML), or it is longer
   than the limit because this notation replaces each local definition by its value. *)
val obt_proof_limit = 20000
fun obt_proof (th: VerifiedTheorems.TheoremRecord) : string option =
  let
    val all = VerifiedTheorems.citationContext th
    (* the entries of `all` that the proof uses, directly or through the types and definitions of others *)
    fun behind seen [] = List.filter (fn (n, _) => List.exists (fn m => m = n) seen) all
      | behind seen (c :: rest) =
          if List.exists (fn m => m = c) seen then behind seen rest
          else behind (c :: seen)
                 (List.concat (List.map (DependentEval.constsOf o #2) (List.filter (fn (n, _) => n = c) all)) @
                  List.concat (List.map (DependentEval.constsOf o DependentEval.definitionBody)
                    (List.filter (fn d => DependentEval.definitionHead d = c) (DependentEval.definitionTable ()))) @ rest)
    fun written constants =
      let val state = {constants = constants, used = ref (TermToObt.keywords @ List.map #1 all), needed = ref [], abbrevs = [], expand = fn t => t}
      in TermToObt.pretty 0 (TermToObt.term state constants (#proofProgram th) (SOME (#statement th))) end
    (* [WHY] The type checker looks through its whole context at each question about a type, and the translation asks one for
       nearly every subterm: with all constants, nine tenths of the time of the export went there (#22). An entry that is
       missing can only make it refuse, never answer differently, and then all are given. *)
    val text = written (behind [] (DependentEval.constsOf (#proofProgram th) @ DependentEval.constsOf (#statement th)))
      handle TermToObt.NotTranslated _ => written all | DependentTypeChecker.TypeError _ => written all
    (* also the characters of a name like \Gamma_{12}; nothing else in the text has them *)
    fun isWord c = Char.isAlphaNum c orelse Char.contains "_'\\{}" c
    fun link word =
      if DisplayName.is_new word then DisplayName.html {old = html_escape, subscript = htSub} word
      else if List.exists (fn r : VerifiedTheorems.TheoremRecord => #name r = word) (#records index)
      then htAA [htAttr "class" "sym-link", htAttr "href" (References.recordPage word)] (html_escape word)
      else case References.lookup word of
               SOME d => htAA [htAttr "class" "sym-link", htAttr "href" (References.declarationHref d)] (html_escape word)
             | NONE => html_escape word
    (* the symbols of tools/view_obt.py *)
    fun symbol word = case word of
        "fn" => g_greek_small_lamda | "Forall" => g_for_all | "Exists" => s_exis | "And" => s_and
      | "Pi" => g_greek_cap_pi | "Sigma" => g_greek_cap_sigma | _ => ""
    val link = fn word => if symbol word = "" then link word else symbol word
    val marks = str_replace "=>" g_rightwards_double_arrow o str_replace "->" g_rightwards_arrow
                o str_replace "*" g_multiplication_sign
    fun html rest =
      if Substring.isEmpty rest then []
      else let val (word, rest) = Substring.splitl isWord rest
               val (other, rest) = Substring.splitl (not o isWord) rest
           in (if Substring.isEmpty word then "" else link (Substring.string word)) ^
              html_escape (marks (Substring.string other)) :: html rest end
  in if size text > obt_proof_limit then NONE else SOME (String.concat (html (Substring.full text))) end
  handle TermToObt.NotTranslated _ => NONE | DependentTypeChecker.TypeError _ => NONE;

fun write_record (th: VerifiedTheorems.TheoremRecord) =
  let val name = #name th
      val in_systems_row =
        if VerifiedTheorems.proofKind th = VerifiedTheorems.Definitional then ""
        else case in_systems_cell name of
                 NONE => ""
               | SOME cell => htTr (htThA [htAttr "class" "field-name"] in_systems_label ^
                                    htTdA [htAttr "class" "field-value"] cell) ^ "\n            "
      val body = render_nbg_sections [("record", "Details", "", [render_nbg_row_with in_systems_row th])] ^
        (case References.lookup name of
             SOME {kind = References.RecordedAxiom, statement = ty, ...} => htH2 "Pedestal declaration" ^ htPre
               (html_escape name ^ " : " ^ linked_term ty)
           | _ => "")
      val kind = VerifiedTheorems.proofKind th
      val label = (case kind of VerifiedTheorems.Derived => "Theorem"
                              | VerifiedTheorems.Definitional => "Definition"
                              | VerifiedTheorems.Axiomatic => "Axiom") ^
                  (if !References.strictPages andalso MKTD2Classification.isSchema name
                   then " schema " else " ")
      val derived = kind = VerifiedTheorems.Derived
      val proof = References.proofPage name
      val _ = if derived then write_both proof (entity_page ("Proof of " ^ html_escape name,
        let
          val term = linked_term (#proofProgram th)
        in
          case obt_proof th of
              SOME text => htH2 "Checked proof" ^ htPreA [htAttr "id" proof_id] text ^
                           htH2 "The same term in the notation of the outline, with its type annotations" ^ htPre term
            | NONE => htH2 "Checked proof" ^ htPreA [htAttr "id" proof_id] term
        end)) else ()
  in write_both (References.recordPage name)
       (entity_page (label ^ html_escape name, body ^
         (if derived then htP (htAA [htAttr "href" proof] "Checked proof") else ""))) end;

(* The outline rows of the records and of the pedestal declarations (outline2_rows); both
   outlines are built from these. *)
fun outline_parts () =
  let val o2rows = outline2_rows ()
      val () = outline2_check_defined o2rows
      val nRecords = List.length (#records index)
  in (List.take (o2rows, nRecords), List.drop (o2rows, nRecords)) end;
(* The outlines of MKTD3 and MKTD2 begin with the rules of the types that .mktd3 files use. *)
val types_file = "mktd3/theories/mktd3_types.obt";
fun rules_notes system =
  "The rules of the types. Not written yet: the universes." ::
  (if system = nameMKTD2 then [nameMKTD2 ^ " restricts these rules further (docs/reference/rules/mktd2_rules.tex); the blocks do not show it."] else []);
fun rules_html system = outline_rules_html types_file (rules_notes system) (valOf (theory_file_fragments types_file "rules"));
fun rules_text system = outline_rules_text types_file (rules_notes system);
fun outline_row (r as (_, kind, name, _, _, _)) =
  unnumbered_row {name = name, kind = kind, html = outline2_html [r], text = outline2_plain [r]};
fun outline_decls_of declRows k = List.filter (fn (_, kind, _, _, _, _) => kind = k) declRows;
(* [WHY] The axioms as declared in the pedestal and the postulates are the last two sections, whatever
   the sections of the .mktd3 files are called: the pages link to the rows of the declared axioms.
   Shared by the MKTD3 and MKTD2 outlines (#8233). The declared axioms share their names with the
   records: the namespace "pedestal" keeps their anchors distinct (pedestal__axm_...). *)
fun outline_with_declarations tree0 declsOf =
  let
    fun collapsed (title, st, rs) =
      OlSection {title = title, expanded = true, namespace = st,
                 children = List.map (fn r => OlItem (outline_row r)) rs}
    val declaredAxioms = collapsed ("Axioms as declared in the pedestal", SOME "pedestal", declsOf "Axm")
  in
    tree0 @ [declaredAxioms, collapsed ("Postulates", NONE, declsOf "Pst")]
  end;

(* Outline occurrences use the declaration of their symbol. The legacy notation printer
   and the AST printer can spell the same page address in two ways. *)
fun prepare_dependent_outline tree =
  let
    fun rows (OlItem row : outline_node) = [row]
      | rows (OlSection {children, ...}) = List.concat (List.map rows children)
    val existing = List.concat (List.map rows tree)
    fun present name = List.exists (fn (row: outline_row) => #name row = name) existing
    val paths = HashArray.hash 256 : bool HashArray.hash
    fun remember path = (HashArray.update (paths, path, true); path)
    val _ = List.app (fn (row: outline_row) => ignore (outline_map_hrefs remember (#html row))) existing
    fun used path = Option.isSome (HashArray.sub (paths, path))
    fun legacy slug = "symbols/" ^ slug ^ ".html"
    fun slugOf page = String.extract (OS.Path.base page, size "mktd3_symbol_", NONE)
    val symbolAliases = List.mapPartial (fn d =>
          if present (#name d) then SOME (legacy (slugOf (#href d)), #name d) else NONE) (#symbols index)
    (* Independent syntax has its own notation row. Where the signature already declares
       the construct, its notation (for example equality) links to the type former. *)
    val formers = [("eq-pred", "Id"), ("pi-binder", "Pi"), ("func-arrow", "Pi"),
                   ("sigma-binder", "Sigma"), ("prod-type", "Sigma"), ("type-iff", "Iff")]
    fun existingTarget slug target =
      case target of SOME name => if present name then SOME name else NONE
        | NONE => case List.find (fn (s, n) => s = slug andalso present n) formers of
                    SOME (_, n) => SOME n | NONE => NONE
    (* the notations that do not belong to one constant *)
    fun referenceForm slug = case slug of
        "mktd3-application" => " " ^ notation_form (NfMixfix "_ _")
      | "exists-binder" => " " ^ notation_form (NfBinder s_exis)
      | "lambda-binder" => " " ^ notation_form (NfBinder g_greek_small_lamda)
      | _ => ""
    fun referenceRow kind (slug, title, page) =
      OlItem (unnumbered_row {name = slug, kind = kind,
        html = htSpanA [htAttr "class" ("ol-kind ol-" ^ kind)] (kind ^ " ") ^
               htAA [htAttr "class" "ol-name", htAttr "href" page] (html_escape slug) ^
               html_escape (referenceForm slug) ^ "   " ^ outline_comment_html title ^ "\n",
        text = kind ^ " " ^ slug ^ referenceForm slug ^ "   " ^ outline_comment_text title ^ "\n"})
    val notations = ("mktd3-application", "Function application", legacy "mktd3-application", NONE) ::
      List.map (fn {href, title, target, ...} => (slugOf href, title, href, target)) (#notation index)
    val active = List.filter (fn (s, _, page, _) => used (legacy s) orelse used page) notations
    val syntax = List.mapPartial (fn (s, title, page, t) =>
          if Option.isSome (existingTarget s t) then NONE else SOME (referenceRow notationWord (s,title,page))) active
    val aliases = List.concat (List.map (fn (s, _, page, t) =>
          let val name = case existingTarget s t of SOME n => n | NONE => s
          in [(legacy s, name), (page, name)] end) active)
    val syntaxSection = OlSection {title = "Notation", expanded = true, namespace = NONE, children = syntax}
    val prepared = outline_prepare {aliases = symbolAliases @ aliases, definitions = [], tree = syntaxSection :: tree}

    (* Move a declaration ahead of its first local use. Other rows keep their order.
       The type formers use primitive notation in their own signatures. *)
    fun arrange namespace (OlSection {title, expanded, namespace = own, children}) =
          let val scope = case own of NONE => namespace | SOME _ => own
              val children' = List.map (arrange scope) children
              fun id (OlItem r) = SOME (outline_derived_name scope (#name r)) | id _ = NONE
              fun uses (OlItem r) =
                    let val refs = ref []
                        fun collect path = (if String.isPrefix "#" path then refs := String.extract (path,1,NONE) :: !refs else (); path)
                    in ignore (outline_map_hrefs collect (#html r)); !refs end
                | uses _ = []
              val named = List.mapPartial (fn n => Option.map (fn k => (k,n)) (id n)) children'
              fun deps k n =
                    let val references = uses n
                    in List.filter (fn (d,_) => d <> k andalso List.exists (fn name => name = d) references) named end
              val done = ref ([] : string list)
              fun emit trail n = case id n of NONE => [n] | SOME k =>
                    if List.exists (fn d => d = k) (!done) then []
                    else if List.exists (fn d => d = k) trail then raise Fail ("cyclic outline declarations: " ^ String.concatWith ", " (k :: trail))
                    else let val prior = List.concat (List.map (fn (_,d) => emit (k :: trail) d) (deps k n))
                         in done := k :: !done; prior @ [n] end
          in OlSection {title = title, expanded = expanded, namespace = own,
                        children = List.concat (List.map (emit []) children')} end
      | arrange _ n = n
    val ordered = List.map (arrange NONE) prepared
  (* the first pass resolved the links; this one numbers the rows in their final order *)
  in outline_prepare {aliases = [], definitions = outline2_definitions (), tree = ordered} end;
