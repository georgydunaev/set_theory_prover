(* ========================================================================= *)
(* Obelisk Proof Assistant -- SML Exporter for Proof Certificates & Bundles  *)
(*                                                                           *)
(* Generates proof certificates, unfolded SML'97 bundles, Lean 4 exports,    *)
(* and directory documentation directly from the SML kernel into             *)
(* obeliskproofassistant.github.io/generated/ in compliance with             *)
(* User Directives #6 and #17 (GL-060 / Issue #52).                          *)
(*                                                                           *)
(* Usage:                                                                    *)
(*   cd /botworkspace/set_theory_prover/program                               *)
(*   poly -q --use export_certificates_and_bundles.ML </dev/null             *)
(* ========================================================================= *)

val _ = use "libs/unicodedefs.ML"; use "libs/system_names.ML"; val _ = use "site/htmltags.ML"; val _ = use "mktd3/dependent_syntax.ML";
val _ = use "mktd3/dependent_eval.ML";
val _ = use "mktd3/dependent_typechecker.ML";
val _ = use "mktd3/verified_theorems.ML";
val _ = use "mktd3/peano_inductive_recursion.ML";
val _ = use "nbg/nbg_compiler.ML";
val _ = use "nbg/nbg_dedukti_exporter.ML";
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

(* verified_theorems.ML loads the files of mktd3LibraryParts; the bundle lists them before it *)
fun with_library_parts (modules: string list) : string list =
  List.concat (List.map (fn m =>
    if m = "mktd3/verified_theorems.ML" then List.map (fn p => "mktd3/" ^ p) mktd3LibraryParts @ [m] else [m]) modules);

val ordered_unfolded_modules : string list = with_library_parts [
  "libs/unicodedefs.ML",
  "libs/system_names.ML",
  "site/htmltags.ML",
  "mktd3/dependent_syntax.ML",
  "odl/dependent_lexer.ML",
  "odl/dependent_parser.ML",
  "mktd3/dependent_eval.ML",
  "mktd3/dependent_typechecker.ML",
  "odl/dependent_computation.ML",
  "odl/odl_module.ML",
  "odl/obelisk_compiler.ML",
  "compiler/compiler_ir.ML",
  "compiler/compiler_erasure.ML",
  "compiler/compiler_lifting.ML",
  "compiler/compiler_printer.ML",
  "compiler/compiler_driver.ML",
  "mktd3/demo_types.ML",
  "experiments/nat_prover.ML",
  "mktd3/verified_theorems.ML",
  "mktd3/mktd2_classification.ML",
  "mktd3/ordinal_theorems.ML",
  "site/export_dedukti.ML",
  "mktd3/peano_inductive_recursion.ML",
  "experiments/unification.ML",
  "experiments/subsumption.ML",
  "experiments/resolution_prover.ML",
  "experiments/tableaux_prover.ML",
  "experiments/tptp_translator.ML",
  "experiments/lcf.ML",
  "nbg/nbg_compiler.ML",
  "nbg/nbg_tactics.ML",
  "nbg/nbg_set_algebra.ML",
  "nbg/nbg_functions.ML",
  "nbg/nbg_relational_algebra.ML",
  "nbg/nbg_function_spaces.ML",
  "nbg/nbg_power_theorems.ML",
  "nbg/nbg_quotients.ML",
  "nbg/nbg_orders.ML",
  "nbg/nbg_regularity.ML",
  "nbg/nbg_choice_theorems.ML",
  "nbg/nbg_limitation_of_size.ML",
  "nbg/nbg_ordinal_properties.ML",
  "nbg/nbg_quat_stage3.ML",
  "nbg/nbg_quat_ext.ML",
  "nbg/nbg_surface_compiler.ML",
  "nbg/nbg_dedukti_exporter.ML",
  "variant_bridge.ML",
  "experiments/hol_definitions.ML",
  "experiments/hol_universe_definitions.ML",
  "types/ast_formatter.ML"
];

val poly_use_tag = "PolyML" ^ ".use";
val library_use_tag = "use o " ^ "mktd3LibraryPath";
val os_exit_tag = "OS.Process" ^ ".exit";

fun filter_module_lines (lines: string list) : string list =
  List.filter (fn line =>
    not (String.isSubstring poly_use_tag line) andalso
    not (String.isSubstring library_use_tag line) andalso
    not (String.isSubstring os_exit_tag line)
  ) lines;

fun render_dedukti_certificate () : string =
  let
    val certs = NBGDeduktiExporter.verifyAll ()
    val _ =
      if List.length certs >= 20 then ()
      else raise Fail "NBGDeduktiExporter.verifyAll failed during Dedukti certificate export"
    val body = NBGDeduktiExporter.generateNBGCertificate ()
    val hdr =
      ("// AUTO-GENERATED FILE " ^ g_em_dash ^ " DO NOT EDIT BY HAND (User Directives #6 & #17).\n") ^
      "// Source: set_theory_prover/program/site/export_certificates_and_bundles.ML & set_theory_prover/program/nbg/nbg_dedukti_exporter.ML\n" ^
      "// Generator: Poly/ML batch exporter (set_theory_prover/program/site/export_certificates_and_bundles.ML)\n" ^
      "// Regenerate: cd /botworkspace/set_theory_prover/program && poly -q --use export_certificates_and_bundles.ML </dev/null\n\n"
  in
    hdr ^ body
  end;

(* Share the checked report renderer; do not duplicate provenance claims. *)
val render_recursion_theorem_cert_json = CertificateExporter.renderRecursionTheoremCertJson;

fun render_lean4_export () : string =
  let
    val (thm_passed, thm_total) = VerifiedTheorems.countVerified ()
    val certs = NBGDeduktiExporter.verifyAll ()
    val _ =
      if thm_passed = thm_total andalso thm_passed >= 90 andalso List.length certs >= 20 then ()
      else raise Fail "Kernel theorem verification failed before Lean 4 export"
  in
    ("-- AUTO-GENERATED FILE " ^ g_em_dash ^ " DO NOT EDIT BY HAND (User Directives #6 & #17).\n") ^
    "-- Source: set_theory_prover/program/site/export_certificates_and_bundles.ML & set_theory_prover/program/mktd3/verified_theorems.ML\n" ^
    "-- Generator: Poly/ML batch exporter (set_theory_prover/program/site/export_certificates_and_bundles.ML)\n" ^
    "-- Regenerate: cd /botworkspace/set_theory_prover/program && poly -q --use export_certificates_and_bundles.ML </dev/null\n" ^
    "--\n" ^
    ("-- Obelisk Proof Assistant " ^ g_em_dash ^ " Lean 4 Exported Theorem Library\n") ^
    "-- The generator emits the Lean proofs below from fixed templates. Its SML preflight separately checked " ^ Int.toString thm_passed ^ (" " ^ nameMKTD3 ^ " library records.\n\n") ^
    "namespace Obelisk.Export\n\n" ^
    ("-- 1. Propositional & Quantifier Core (" ^ nameMKTD1 ^ "-theory / " ^ nameMKTD3 ^ "-theory)\n") ^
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
    ("-- 3. Morse-Kelley / NBG Set & Class Algebra Interface (" ^ nameMKTD1 ^ "-theory / " ^ nameMKTD3 ^ "-theory)\n") ^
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
      " * AUTO-GENERATED FILE -- DO NOT EDIT BY HAND (User Directives #6 & #17).\n" ^
      " * Source: set_theory_prover/program/site/export_certificates_and_bundles.ML (unfolding the kernel/prover modules in set_theory_prover/program/)\n" ^
      " * Generator: Poly/ML batch exporter (set_theory_prover/program/site/export_certificates_and_bundles.ML)\n" ^
      " * Regenerate: cd /botworkspace/set_theory_prover/program && poly -q --use export_certificates_and_bundles.ML </dev/null\n" ^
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
          val raw_lines = read_all_lines rel_path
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
      "      val (ordPassed, ordTotal, _) = OrdinalTheorems.runVerification ()\n" ^
      "      val _ = PeanoInductiveRecursion.runVerification ()\n" ^
      "      val nbgCerts = NBGDeduktiExporter.verifyAll ()\n" ^
      "      val nbgCertCount = List.length nbgCerts\n" ^
      "      val (bridgePassed, bridgeTotal, bridgeOk) = VariantBridge.verifyAllBridgedTheorems ()\n" ^
      "      val _ = if bridgeOk then () else raise Fail \"VariantBridge verification failed\"\n" ^
      "    in\n" ^
      ("      print (\"[ObeliskMonolithicMain] Verified \" ^ Int.toString natCount ^ \" NatProver theorems, \" ^ Int.toString thmPassed ^ \"/\" ^ Int.toString thmCount ^ \" kernel theorems, \" ^ Int.toString ordPassed ^ \"/\" ^ Int.toString ordTotal ^ \" ordinal theorems, \" ^ Int.toString nbgCertCount ^ \" Dedukti exports (not checked by Dedukti), and \" ^ Int.toString bridgePassed ^ \"/\" ^ Int.toString bridgeTotal ^ \" " ^ nameMKTD1 ^ "/" ^ nameMKTD3 ^ " bridged theorems.\\n\")\n") ^
      "    end\n" ^
      "end;\n\n" ^
      "val _ = ObeliskMonolithicMain.runVerification ();\n" ^
      "(*** END MONOLITHIC VERIFICATION ENTRYPOINT ***)\n"
  in
    hdr ^ String.concat module_blocks ^ ftr
  end;

fun render_generated_readme () : string =
  htCommentOpen ^ "\n" ^ ("  AUTO-GENERATED FILE " ^ g_em_dash ^ " DO NOT EDIT BY HAND (User Directives #6 & #17).\n") ^ "  Source: set_theory_prover/program/site/export_certificates_and_bundles.ML\n  Generator: Poly/ML batch exporter (set_theory_prover/program/site/export_certificates_and_bundles.ML)\n  Regenerate: cd /botworkspace/set_theory_prover/program && poly -q --use export_certificates_and_bundles.ML </dev/null\n" ^ htCommentClose ^ ("\n\n# Generated Formal Reference, Proof Certificates & Export Bundles (`generated/`)\n\n**Policy (User Directives #6 & #17):**\n\n- Every file inside `obeliskproofassistant.github.io/generated/` is produced **exclusively** by running Standard ML (`.ML`) generator scripts in `set_theory_prover/program/` via Poly/ML (`poly -q --use ...`).\n- AI processes and human operators must **never** hand-edit or Python-generate files inside `generated/`.\n- Every generated artifact carries an explicit User Directive #6 provenance header stating its `.ML` source file, generator script, and exact regeneration command.\n\n## Strict " ^ nameMKTD1 ^ " / " ^ nameMKTD3 ^ " Taxonomy (User Directives #15 & #19)\n\nAcross all generated specifications, proof certificates, and symbol pages, Obelisk uses the strict two-tier nomenclature:\n\n1. **Logical Frameworks**: `" ^ nameMKTD1 ^ "-framework`, `" ^ nameMKTD3 ^ "-framework`\n2. **Proof Assistant Systems / Provers**: `" ^ nameMKTD1 ^ "-system` (`" ^ nameMKTD1 ^ "-prover`), `" ^ nameMKTD3 ^ "-system` (`" ^ nameMKTD3 ^ "-prover`)\n3. **Theories**: `" ^ nameMKTD1 ^ "-theory`, `" ^ nameMKTD3 ^ "-theory`\n\n## Regeneration Commands\n\nRun from `/botworkspace/set_theory_prover/program`:\n\n```bash\n# 1. Generate the " ^ nameMKTD1 ^ ", " ^ nameMKTD3 ^ " and " ^ nameMKTD2 ^ " pages (one export per system) with the report certificate\nbash ../tools/export_site.sh\n\n# 2. Generate proof certificates, Lean 4 export, unfolded SML'97 bundle, and this README.md\npoly -q --use export_certificates_and_bundles.ML </dev/null\n```\n\n## Directory Contents\n\n- [" ^ nameMKTD1 ^ " reference](../" ^ nameMKTD1 ^ "/index.html), [" ^ nameMKTD2 ^ " reference](../" ^ nameMKTD2 ^ "/index.html) and [" ^ nameMKTD3 ^ " reference](../" ^ nameMKTD3 ^ "/index.html) are the entry points of the three systems; their pages are at the site root, this directory holds the data files.\n- Each assistant has its own `theorems/`, `proofs/`, `definitions/`, `axioms/`, and `symbols/` pages. Follow a theorem name from its outline, then follow the proof link for the checked derivation or proof program.\n- The HTML outlines are `../" ^ nameMKTD1 ^ "/outline.html`, `../" ^ nameMKTD2 ^ "/outline.html` and `../" ^ nameMKTD3 ^ "/outline.html` (each a short name for the stored page `" ^ nameMKTD1 ^ "_outline.html` and so on). The plain-text outlines (`" ^ nameMKTD1 ^ "_outline.txt`, ...) and the JSON reports (`theory_db.json`, `" ^ nameMKTD3 ^ "_library.json`, `" ^ nameMKTD2 ^ "_library.json`) are here.\n- `certificates/nbg_propositions_as_types.lp`: Experimental Lambdapi-format output. External checking by Lambdapi or Dedukti remains unverified.\n- `certificates/recursion_theorem_zf.cert.json`: Arithmetic and induction check report with explicit helper assumptions (legacy filename; not a general ZF recursion proof).\n- `export/ObeliskTheorems.lean`: Standalone Lean examples emitted from fixed proof templates. Run `lean export/ObeliskTheorems.lean` from this directory to check those examples.\n- `export/obelisk_unfolded.ML`: Standalone " ^ nameMKTD3 ^ " SML bundle tested with Poly/ML. CakeML compatibility is checked by a source linter.\n");

val _ = (
  ensure_dir generated_out_dir;
  ensure_dir (generated_out_dir ^ "/certificates");
  ensure_dir (generated_out_dir ^ "/export");
  write_generated_file "certificates/nbg_propositions_as_types.lp" (render_dedukti_certificate ());
  write_generated_file "certificates/recursion_theorem_zf.cert.json" (render_recursion_theorem_cert_json ());
  write_generated_file "export/ObeliskTheorems.lean" (render_lean4_export ());
  write_generated_file "export/obelisk_unfolded.ML" (render_unfolded_sml_bundle ());
  write_generated_file "README.md" (render_generated_readme ());
  print "[export_certificates_and_bundles] all artifacts generated.\n"
);
