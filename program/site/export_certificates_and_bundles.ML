(* ========================================================================= *)
(* Obelisk Proof Assistant -- SML Exporter for Proof Certificates & Bundles  *)
(*                                                                           *)
(* Generates proof certificates, unfolded SML'97 bundles, Lean 4 exports,    *)
(* and directory documentation directly from the SML pedestal into             *)
(* obeliskproofassistant.github.io/generated/ (by AGENTS.md principle 2,     *)
(* define then generate).                                                    *)
(*                                                                           *)
(* Usage:                                                                    *)
(*   cd /botworkspace/set_theory_prover/program                               *)
(*   poly -q --use site/export_certificates_and_bundles.ML </dev/null             *)
(* ========================================================================= *)

val _ = use "shared/libs/unicodedefs.ML"; use "shared/libs/system_names.ML"; val _ = use "shared/html/htmltags.ML"; val _ = use "mktd3/pedestal/dependent_syntax.ML";
val _ = use "mktd3/pedestal/dependent_substitution.ML";
val _ = use "mktd3/pedestal/dependent_reduction.ML";
val _ = use "mktd3/pedestal/dependent_definitions.ML";
val _ = use "mktd3/pedestal/dependent_eval.ML";
val _ = use "mktd3/pedestal/dependent_typechecker.ML";
val _ = use "mktd3/library/verified_theorems.ML";
val _ = use "mktd3/library/peano_inductive_recursion.ML";
val _ = use "mktd3/surface/proof_expressions.ML";
val _ = use "site/certificate_exporter.ML";

val generated_out_dir =
  case OS.Process.getEnv "OBELISK_GEN_DIR" of
      SOME d => d
    | NONE => "../../obeliskproofassistant.github.io/generated";

fun ensure_dir path =
  (OS.FileSys.mkDir path handle _ => ());

fun write_generated_file (rel_path: string) (content: string) =
  let
    val full_path = generated_out_dir ^ "/" ^ rel_path
    val os = TextIO.openOut full_path
    val _ = TextIO.output (os, content)
    val _ = TextIO.closeOut os
  in
    print ("[export_certificates_and_bundles] Wrote " ^ full_path ^ "\n")
  end;

fun read_all_lines (path: string) : string list =
  let
    val ins = TextIO.openIn path
    fun loop acc =
      case TextIO.inputLine ins of
          NONE => (TextIO.closeIn ins; List.rev acc)
        | SOME line => loop (line :: acc)
  in
    loop []
  end;

(* verified_theorems.ML loads these files; the bundle lists them before it. *)
val theory_source = "mktd3/theories/theory_source.ML";
val library_parts = ["shared/libs/discouraged_usage.ML", "shared/libs/display_name.ML", "mktd3/library/library_base.ML", "mktd3/theories/theory_reader.ML", theory_source, "mktd3/theories/pedestal_term_reader.ML"];
fun with_library_parts (modules: string list) : string list =
  List.concat (List.map (fn m =>
    if m = "mktd3/library/verified_theorems.ML" then library_parts @ [m] else [m]) modules);

val ordered_unfolded_modules : string list = with_library_parts [
  "shared/libs/unicodedefs.ML",
  "shared/libs/system_names.ML",
  "shared/html/htmltags.ML",
  "mktd3/pedestal/dependent_syntax.ML",
  "mktd3/odl/dependent_lexer.ML",
  "mktd3/odl/dependent_parser.ML",
  "mktd3/pedestal/dependent_substitution.ML",
  "mktd3/pedestal/dependent_reduction.ML",
  "mktd3/pedestal/dependent_definitions.ML",
  "mktd3/pedestal/dependent_eval.ML",
  "mktd3/pedestal/dependent_typechecker.ML",
  "mktd3/odl/dependent_computation.ML",
  "mktd3/odl/odl_module.ML",
  "mktd3/odl/obelisk_compiler.ML",
  "mktd3/compiler/compiler_ir.ML",
  "mktd3/compiler/compiler_erasure.ML",
  "mktd3/compiler/compiler_lifting.ML",
  "mktd3/compiler/compiler_printer.ML",
  "mktd3/compiler/compiler_driver.ML",
  "mktd3/library/demo_types.ML",
  "experiments/nat_prover.ML",
  "mktd3/library/verified_theorems.ML",
  "mktd2/mktd2_classification.ML",
  "mktd3/library/peano_inductive_recursion.ML",
  "experiments/unification.ML",
  "experiments/subsumption.ML",
  "experiments/resolution_prover.ML",
  "experiments/tableaux_prover.ML",
  "experiments/tptp_translator.ML",
  "experiments/lcf.ML",
  "mktd3/surface/proof_expressions.ML",
  "mktd3/surface/proof_expression_tactics.ML",
  "mktd3/library/nbg_set_algebra.ML",
  "mktd3/library/nbg_functions.ML",
  "mktd3/library/nbg_relational_algebra.ML",
  "mktd3/library/nbg_function_spaces.ML",
  "mktd3/library/nbg_power_theorems.ML",
  "mktd3/library/nbg_quotients.ML",
  "mktd3/library/nbg_orders.ML",
  "mktd3/library/nbg_regularity.ML",
  "mktd3/library/nbg_choice_theorems.ML",
  "mktd3/library/nbg_limitation_of_size.ML",
  "mktd3/library/nbg_ordinal_properties.ML",
  "mktd3/library/nbg_quat_stage3.ML",
  "mktd3/library/nbg_quat_ext.ML",
  "mktd3/surface/proof_expression_reader.ML",
  "bridge/variant_bridge.ML",
  "experiments/hol_definitions.ML",
  "experiments/hol_universe_definitions.ML",
  "mktd1/library/ast_formatter.ML"
];

val poly_use_tag = "PolyML" ^ ".use";
val library_use_tag = "use (" ^ "mktd3Path";
val os_exit_tag = "OS.Process" ^ ".exit";

fun filter_module_lines (lines: string list) : string list =
  List.filter (fn line =>
    not (String.isSubstring poly_use_tag line) andalso
    not (String.isSubstring library_use_tag line) andalso
    not (String.isSubstring os_exit_tag line)
  ) lines;

(* [WHY] (#8438) verified_theorems.ML reads the records from the .mktd3 files when it is loaded. The bundle has
   their texts in it, so it loads in an empty folder: this structure stands there for theory_source.ML. *)
fun embedded_theory_source () : string list =
  let
    val folder = "mktd3/theories/"
    val dir = OS.FileSys.openDir folder
    fun names acc = case OS.FileSys.readDir dir of NONE => acc | SOME f => names (f :: acc)
    val files = List.filter (String.isSuffix ".mktd3") (names [])
    val _ = OS.FileSys.closeDir dir
    (* the folder lists its files in no fixed order *)
    fun insert (x : string, []) = [x]
      | insert (x, y :: ys) = if x < y then x :: y :: ys else y :: insert (x, ys)
    fun text f =
      "    (\"" ^ f ^ "\", String.concat [\n" ^
      String.concatWith ",\n" (List.map (fn l => "      \"" ^ String.toString l ^ "\"") (read_all_lines (folder ^ f))) ^ "])"
  in
    ["structure TheorySource =\nstruct\n  val library : string = \"library.mktd3\"\n  val files : (string * string) list = [\n",
     String.concatWith ",\n" (List.map text (List.foldl insert [] files)),
     "]\n  fun read (path : string) : string =\n    case List.find (fn (f, _) => f = path) files of\n" ^
     "        SOME (_, text) => text\n      | NONE => raise Fail (\"not in the bundle: \" ^ path)\nend;\n"]
  end;

(* Share the checked report renderer; do not duplicate provenance claims. *)
val render_recursion_theorem_cert_json = CertificateExporter.renderRecursionTheoremCertJson;

fun render_lean4_export () : string =
  let
    val (thm_passed, thm_total) = VerifiedTheorems.countVerified ()
    val _ =
      if thm_passed = thm_total andalso thm_passed >= 90 then ()
      else raise Fail "Pedestal theorem verification failed before Lean 4 export"
  in
    ("-- AUTO-GENERATED FILE " ^ g_em_dash ^ " DO NOT EDIT BY HAND.\n") ^
    "-- Source: set_theory_prover/program/site/export_certificates_and_bundles.ML & set_theory_prover/program/mktd3/library/verified_theorems.ML\n" ^
    "-- Generator: Poly/ML batch exporter (set_theory_prover/program/site/export_certificates_and_bundles.ML)\n" ^
    "-- Regenerate: cd /botworkspace/set_theory_prover/program && poly -q --use site/export_certificates_and_bundles.ML </dev/null\n" ^
    "--\n" ^
    ("-- Obelisk Proof Assistant " ^ g_em_dash ^ " Lean 4 Exported Theorem Library\n") ^
    "-- The generator emits the Lean proofs below from fixed templates. Its SML preflight separately checked " ^ Int.toString thm_passed ^ (" " ^ nameMKTD3 ^ " library records.\n\n") ^
    "namespace Obelisk.Export\n\n" ^
    ("-- 1. Propositional & Quantifier Core (" ^ nameMKTD1A ^ "-theory / " ^ nameMKTD3 ^ "-theory)\n") ^
    ("theorem thm_01_id (A : Prop) : A " ^ g_rightwards_arrow ^ " A :=\n") ^
    "  fun h => h\n\n" ^
    ("theorem thm_02_const (A B : Prop) : A " ^ g_rightwards_arrow ^ " B " ^ g_rightwards_arrow ^ " A :=\n") ^
    "  fun ha _ => ha\n\n" ^
    "theorem thm_03_s_comb (A B C : Prop) :\n" ^
    ("    (A " ^ g_rightwards_arrow ^ " B " ^ g_rightwards_arrow ^ " C) " ^ g_rightwards_arrow ^ " (A " ^ g_rightwards_arrow ^ " B) " ^ g_rightwards_arrow ^ " A " ^ g_rightwards_arrow ^ " C :=\n") ^
    "  fun f g a => f a (g a)\n\n" ^
    "theorem thm_04_comp (A B C : Prop) :\n" ^
    ("    (B " ^ g_rightwards_arrow ^ " C) " ^ g_rightwards_arrow ^ " (A " ^ g_rightwards_arrow ^ " B) " ^ g_rightwards_arrow ^ " A " ^ g_rightwards_arrow ^ " C :=\n") ^
    "  fun f g a => f (g a)\n\n" ^
    ("theorem thm_06_and_comm (A B : Prop) : A " ^ g_logical_and ^ " B " ^ g_rightwards_arrow ^ " B " ^ g_logical_and ^ " A :=\n") ^
    "  fun h => And.intro h.right h.left\n\n" ^
    ("theorem thm_07_and_assoc (A B C : Prop) : (A " ^ g_logical_and ^ " B) " ^ g_logical_and ^ " C " ^ g_rightwards_arrow ^ " A " ^ g_logical_and ^ " (B " ^ g_logical_and ^ " C) :=\n") ^
    "  fun h => And.intro h.left.left (And.intro h.left.right h.right)\n\n" ^
    ("theorem thm_08_or_comm (A B : Prop) : A " ^ g_logical_or ^ " B " ^ g_rightwards_arrow ^ " B " ^ g_logical_or ^ " A :=\n") ^
    "  fun h => Or.elim h (fun ha => Or.inr ha) (fun hb => Or.inl hb)\n\n" ^
    ("theorem thm_09_curry (A B C : Prop) : (A " ^ g_logical_and ^ " B " ^ g_rightwards_arrow ^ " C) " ^ g_rightwards_arrow ^ " A " ^ g_rightwards_arrow ^ " B " ^ g_rightwards_arrow ^ " C :=\n") ^
    "  fun f a b => f (And.intro a b)\n\n" ^
    ("theorem thm_10_uncurry (A B C : Prop) : (A " ^ g_rightwards_arrow ^ " B " ^ g_rightwards_arrow ^ " C) " ^ g_rightwards_arrow ^ " A " ^ g_logical_and ^ " B " ^ g_rightwards_arrow ^ " C :=\n") ^
    "  fun f h => f h.left h.right\n\n" ^
    ("theorem thm_11_contrapositive (A B : Prop) : (A " ^ g_rightwards_arrow ^ " B) " ^ g_rightwards_arrow ^ " " ^ g_not_sign ^ " B " ^ g_rightwards_arrow ^ " " ^ g_not_sign ^ " A :=\n") ^
    "  fun f nb a => nb (f a)\n\n" ^
    ("theorem thm_12_double_neg_intro (A : Prop) : A " ^ g_rightwards_arrow ^ " " ^ g_not_sign ^ " " ^ g_not_sign ^ " A :=\n") ^
    "  fun a na => na a\n\n" ^
    ("theorem thm_13_triple_neg (A : Prop) : " ^ g_not_sign ^ " " ^ g_not_sign ^ " " ^ g_not_sign ^ " A " ^ g_rightwards_arrow ^ " " ^ g_not_sign ^ " A :=\n") ^
    "  fun nnna a => nnna (fun na => na a)\n\n" ^
    "theorem thm_14_dist_and_or (A B C : Prop) :\n" ^
    ("    A " ^ g_logical_and ^ " (B " ^ g_logical_or ^ " C) " ^ g_rightwards_arrow ^ " (A " ^ g_logical_and ^ " B) " ^ g_logical_or ^ " (A " ^ g_logical_and ^ " C) :=\n") ^
    "  fun h => Or.elim h.right\n" ^
    "    (fun hb => Or.inl (And.intro h.left hb))\n" ^
    "    (fun hc => Or.inr (And.intro h.left hc))\n\n" ^
    ("theorem thm_15_demorgan_or_not (A B : Prop) : (" ^ g_not_sign ^ " A " ^ g_logical_and ^ " " ^ g_not_sign ^ " B) " ^ g_left_right_arrow ^ " " ^ g_not_sign ^ " (A " ^ g_logical_or ^ " B) :=\n") ^
    "  Iff.intro\n" ^
    "    (fun h hab => Or.elim hab (fun ha => h.left ha) (fun hb => h.right hb))\n" ^
    "    (fun hnab => And.intro (fun ha => hnab (Or.inl ha)) (fun hb => hnab (Or.inr hb)))\n\n" ^
    ("-- 2. Dependent Quantifier Laws (" ^ nameMKTD3 ^ "-system)\n") ^
    ("theorem thm_16_forall_impl_dist {" ^ g_greek_small_alpha ^ " : Type} (P Q : " ^ g_greek_small_alpha ^ " " ^ g_rightwards_arrow ^ " Prop) :\n") ^
    ("    (" ^ g_for_all ^ " x, P x " ^ g_rightwards_arrow ^ " Q x) " ^ g_rightwards_arrow ^ " (" ^ g_for_all ^ " x, P x) " ^ g_rightwards_arrow ^ " (" ^ g_for_all ^ " x, Q x) :=\n") ^
    "  fun hpq hp x => hpq x (hp x)\n\n" ^
    ("theorem thm_17_forall_and {" ^ g_greek_small_alpha ^ " : Type} (P Q : " ^ g_greek_small_alpha ^ " " ^ g_rightwards_arrow ^ " Prop) :\n") ^
    ("    (" ^ g_for_all ^ " x, P x " ^ g_logical_and ^ " Q x) " ^ g_left_right_arrow ^ " (" ^ g_for_all ^ " x, P x) " ^ g_logical_and ^ " (" ^ g_for_all ^ " x, Q x) :=\n") ^
    "  Iff.intro\n" ^
    "    (fun h => And.intro (fun x => (h x).left) (fun x => (h x).right))\n" ^
    "    (fun h x => And.intro (h.left x) (h.right x))\n\n" ^
    ("theorem thm_18_forall_swap {" ^ g_greek_small_alpha ^ " " ^ g_greek_small_beta ^ " : Type} (R : " ^ g_greek_small_alpha ^ " " ^ g_rightwards_arrow ^ " " ^ g_greek_small_beta ^ " " ^ g_rightwards_arrow ^ " Prop) :\n") ^
    ("    (" ^ g_for_all ^ " x y, R x y) " ^ g_rightwards_arrow ^ " (" ^ g_for_all ^ " y x, R x y) :=\n") ^
    "  fun h y x => h x y\n\n" ^
    ("theorem thm_19_exists_swap {" ^ g_greek_small_alpha ^ " " ^ g_greek_small_beta ^ " : Type} (R : " ^ g_greek_small_alpha ^ " " ^ g_rightwards_arrow ^ " " ^ g_greek_small_beta ^ " " ^ g_rightwards_arrow ^ " Prop) :\n") ^
    ("    (" ^ g_there_exists ^ " x y, R x y) " ^ g_rightwards_arrow ^ " (" ^ g_there_exists ^ " y x, R x y) :=\n") ^
    ("  fun " ^ g_math_left_angle_bracket ^ "x, " ^ g_math_left_angle_bracket ^ "y, h" ^ g_math_right_angle_bracket ^ g_math_right_angle_bracket ^ " => " ^ g_math_left_angle_bracket ^ "y, " ^ g_math_left_angle_bracket ^ "x, h" ^ g_math_right_angle_bracket ^ g_math_right_angle_bracket ^ "\n\n") ^
    ("theorem thm_20_exists_forall {" ^ g_greek_small_alpha ^ " " ^ g_greek_small_beta ^ " : Type} (R : " ^ g_greek_small_alpha ^ " " ^ g_rightwards_arrow ^ " " ^ g_greek_small_beta ^ " " ^ g_rightwards_arrow ^ " Prop) :\n") ^
    ("    (" ^ g_there_exists ^ " x, " ^ g_for_all ^ " y, R x y) " ^ g_rightwards_arrow ^ " (" ^ g_for_all ^ " y, " ^ g_there_exists ^ " x, R x y) :=\n") ^
    ("  fun " ^ g_math_left_angle_bracket ^ "x, h" ^ g_math_right_angle_bracket ^ " y => " ^ g_math_left_angle_bracket ^ "x, h y" ^ g_math_right_angle_bracket ^ "\n\n") ^
    ("-- 3. Morse-Kelley / NBG Set & Class Algebra Interface (" ^ nameMKTD1A ^ "-theory / " ^ nameMKTD3 ^ "-theory)\n") ^
    "opaque Class : Type\n" ^
    ("opaque Mem : Class " ^ g_rightwards_arrow ^ " Class " ^ g_rightwards_arrow ^ " Prop\n") ^
    ("infix:50 \" " ^ g_element_of ^ g_latin_subscript_small_k ^ " \" => Mem\n\n") ^
    ("def Subclass (X Y : Class) : Prop := " ^ g_for_all ^ " z : Class, z " ^ g_element_of ^ g_latin_subscript_small_k ^ " X " ^ g_rightwards_arrow ^ " z " ^ g_element_of ^ g_latin_subscript_small_k ^ " Y\n") ^
    ("infix:50 \" " ^ g_subset_of_or_equal_to ^ g_latin_subscript_small_k ^ " \" => Subclass\n\n") ^
    ("theorem nbg_01_subclass_refl (X : Class) : X " ^ g_subset_of_or_equal_to ^ g_latin_subscript_small_k ^ " X :=\n") ^
    "  fun _ hz => hz\n\n" ^
    "theorem nbg_02_subclass_trans (X Y Z : Class) :\n" ^
    ("    X " ^ g_subset_of_or_equal_to ^ g_latin_subscript_small_k ^ " Y " ^ g_rightwards_arrow ^ " Y " ^ g_subset_of_or_equal_to ^ g_latin_subscript_small_k ^ " Z " ^ g_rightwards_arrow ^ " X " ^ g_subset_of_or_equal_to ^ g_latin_subscript_small_k ^ " Z :=\n") ^
    "  fun hxy hyz z hzx => hyz z (hxy z hzx)\n\n" ^
    "end Obelisk.Export\n"
  end;

fun render_unfolded_sml_bundle () : string =
  let
    val hdr =
      "(**\n" ^
      " * AUTO-GENERATED FILE -- DO NOT EDIT BY HAND.\n" ^
      " * Source: set_theory_prover/program/site/export_certificates_and_bundles.ML (unfolding the pedestal/prover modules in set_theory_prover/program/)\n" ^
      " * Generator: Poly/ML batch exporter (set_theory_prover/program/site/export_certificates_and_bundles.ML)\n" ^
      " * Regenerate: cd /botworkspace/set_theory_prover/program && poly -q --use site/export_certificates_and_bundles.ML </dev/null\n" ^
      " *\n" ^
      " * Obelisk Proof Assistant -- Unfolded Monolithic Standard ML (SML'97) Source\n" ^
      " * Compatible with both Poly/ML (v5.7.1+) and CakeML (v2000+).\n" ^
      " *\n" ^
      " * Verify with Poly/ML:\n" ^
      " *   poly -q --error-exit < generated/export/obelisk_unfolded.ML\n" ^
      " *)\n\n"
    val module_blocks =
      List.map (fn rel_path =>
        let
          val raw_lines = if rel_path = theory_source then embedded_theory_source () else read_all_lines rel_path
          val clean_lines = filter_module_lines raw_lines
        in
          "(*** BEGIN MODULE: " ^ rel_path ^ " ***)\n" ^
          String.concat clean_lines ^
          "\n(*** END MODULE: " ^ rel_path ^ " ***)\n\n"
        end
      ) ordered_unfolded_modules
    val ftr =
      "(*** BEGIN MONOLITHIC VERIFICATION ENTRYPOINT ***)\n" ^
      "structure ObeliskMonolithicMain = struct\n" ^
      "  fun runVerification () : unit =\n" ^
      "    let\n" ^
      "      val natResults = NatProver.proveAll ()\n" ^
      "      val natCount = List.length natResults\n" ^
      "      val (thmPassed, thmCount) = VerifiedTheorems.countVerified ()\n" ^
      "      val _ = if thmPassed = thmCount then () else raise Fail (\"VerifiedTheorems failed: \" ^ Int.toString thmPassed ^ \"/\" ^ Int.toString thmCount)\n" ^
      "      val _ = PeanoInductiveRecursion.runVerification ()\n" ^
      "      val (bridgePassed, bridgeTotal, bridgeOk) = VariantBridge.verifyAllBridgedTheorems ()\n" ^
      "      val _ = if bridgeOk then () else raise Fail \"VariantBridge verification failed\"\n" ^
      "    in\n" ^
      ("      print (\"[ObeliskMonolithicMain] Verified \" ^ Int.toString natCount ^ \" NatProver theorems, \" ^ Int.toString thmPassed ^ \"/\" ^ Int.toString thmCount ^ \" pedestal theorems and \" ^ Int.toString bridgePassed ^ \"/\" ^ Int.toString bridgeTotal ^ \" " ^ nameMKTD1A ^ "/" ^ nameMKTD3 ^ " bridged theorems.\\n\")\n") ^
      "    end\n" ^
      "end;\n\n" ^
      "val _ = ObeliskMonolithicMain.runVerification ();\n" ^
      "(*** END MONOLITHIC VERIFICATION ENTRYPOINT ***)\n"
  in
    hdr ^ String.concat module_blocks ^ ftr
  end;

fun render_generated_readme () : string =
  htCommentOpen ^ "\n" ^ ("  AUTO-GENERATED FILE " ^ g_em_dash ^ " DO NOT EDIT BY HAND.\n") ^ "  Source: set_theory_prover/program/site/export_certificates_and_bundles.ML\n  Generator: Poly/ML batch exporter (set_theory_prover/program/site/export_certificates_and_bundles.ML)\n  Regenerate: cd /botworkspace/set_theory_prover/program && poly -q --use site/export_certificates_and_bundles.ML </dev/null\n" ^ htCommentClose ^ ("\n\n# Generated Formal Reference, Proof Certificates & Export Bundles (`generated/`)\n\n**Policy (User Directives #6 & #17):**\n\n- Every file inside `obeliskproofassistant.github.io/generated/` is produced **exclusively** by running Standard ML (`.ML`) generator scripts in `set_theory_prover/program/` via Poly/ML (`poly -q --use ...`).\n- AI processes and human operators must **never** hand-edit or Python-generate files inside `generated/`.\n- Every generated artifact carries an explicit User Directive #6 provenance header stating its `.ML` source file, generator script, and exact regeneration command.\n\n## Strict " ^ nameMKTD1A ^ " / " ^ nameMKTD3 ^ " Taxonomy (User Directives #15 & #19)\n\nAcross all generated specifications, proof certificates, and symbol pages, Obelisk uses the strict two-tier nomenclature:\n\n1. **Logical Frameworks**: `" ^ nameMKTD1A ^ "-framework`, `" ^ nameMKTD3 ^ "-framework`\n2. **Proof Assistant Systems / Provers**: `" ^ nameMKTD1A ^ "-system` (`" ^ nameMKTD1A ^ "-prover`), `" ^ nameMKTD3 ^ "-system` (`" ^ nameMKTD3 ^ "-prover`)\n3. **Theories**: `" ^ nameMKTD1A ^ "-theory`, `" ^ nameMKTD3 ^ "-theory`\n\n## Regeneration Commands\n\nRun from `/botworkspace/set_theory_prover/program`:\n\n```bash\n# 1. Generate the " ^ nameMKTD1A ^ ", " ^ nameMKTD3 ^ " and " ^ nameMKTD2 ^ " pages (one export per system) with the report certificate\nbash ../tools/export_site.sh\n\n# 2. Generate proof certificates, Lean 4 export, unfolded SML'97 bundle, and this README.md\npoly -q --use site/export_certificates_and_bundles.ML </dev/null\n```\n\n## Directory Contents\n\n- [" ^ nameMKTD1A ^ " reference](../" ^ nameMKTD1A ^ "/index.html), [" ^ nameMKTD2 ^ " reference](../" ^ nameMKTD2 ^ "/index.html) and [" ^ nameMKTD3 ^ " reference](../" ^ nameMKTD3 ^ "/index.html) are the entry points of the three systems; their pages are at the site root, this directory holds the data files.\n- Each assistant has its own `theorems/`, `proofs/`, `definitions/`, `axioms/`, and `symbols/` pages. Follow a theorem name from its outline, then follow the proof link for the checked derivation or proof program.\n- The HTML outlines are `../" ^ nameMKTD1A ^ "/outline.html`, `../" ^ nameMKTD2 ^ "/outline.html` and `../" ^ nameMKTD3 ^ "/outline.html` (each a short name for the stored page `" ^ nameMKTD1A ^ "_outline.html` and so on). The plain-text outlines (`" ^ nameMKTD1A ^ "_outline.txt`, ...) and the JSON reports (`theory_db.json`, `" ^ nameMKTD3 ^ "_library.json`, `" ^ nameMKTD2 ^ "_library.json`) are here.\n- `certificates/recursion_theorem_zf.cert.json`: Arithmetic and induction check report with explicit helper assumptions (legacy filename; not a general ZF recursion proof).\n- `export/ObeliskTheorems.lean`: Standalone Lean examples emitted from fixed proof templates. Run `lean export/ObeliskTheorems.lean` from this directory to check those examples.\n- `export/obelisk_unfolded.ML`: Standalone " ^ nameMKTD3 ^ " SML bundle tested with Poly/ML. CakeML compatibility is checked by a source linter.\n");

val _ = (
  ensure_dir generated_out_dir;
  ensure_dir (generated_out_dir ^ "/certificates");
  ensure_dir (generated_out_dir ^ "/export");
  write_generated_file "certificates/recursion_theorem_zf.cert.json" (render_recursion_theorem_cert_json ());
  write_generated_file "export/ObeliskTheorems.lean" (render_lean4_export ());
  write_generated_file "export/obelisk_unfolded.ML" (render_unfolded_sml_bundle ());
  write_generated_file "README.md" (render_generated_readme ());
  print "[export_certificates_and_bundles] all artifacts generated.\n"
);
