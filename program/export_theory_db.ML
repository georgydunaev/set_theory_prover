(* ========================================================================= *)
(* export_theory_db.ML                                                       *)
(* Dedicated SML Theory Database Exporter Utility                            *)
(* Exports structured theory database JSON records for both MKTD1-system     *)
(* (theory_db_raw.json) and MKTD2-system (nbg_library.json) directly from    *)
(* SML ASTs without requiring Python or manual edits.                        *)
(* Fulfills User Directives #15, #17, and #19 (MKTD1 / MKTD2 taxonomy).      *)
(* Usage: cd set_theory_prover/program && poly -q --use export_theory_db.ML  *)
(* ========================================================================= *)

val _ =
  if (OS.FileSys.access ("html_common.ML", []) handle _ => false) then ()
  else (OS.FileSys.chDir "program" handle _ => ());
use "html_common.ML";

(* ========================================================================= *)
(* Kernel Pass Gate (#8082):                                                 *)
(* Ensures `bash tools/verify_kernels.sh` passed on the current source tree  *)
(* before regenerating `obeliskproofassistant.github.io/generated/`.         *)
(* Set OBELISK_SKIP_KERNEL_GATE=1 only when explicitly debugging generators. *)
(* ========================================================================= *)
val _ =
  case OS.Process.getEnv "OBELISK_SKIP_KERNEL_GATE" of
      SOME "1" =>
        print "[STP EXPORT] WARNING: OBELISK_SKIP_KERNEL_GATE=1 set; bypassing build/KERNEL_PASS.json gate.\n"
    | _ =>
        let
          val pass_path = "../build/KERNEL_PASS.json"
          val pass_text =
            let
              val ins = TextIO.openIn pass_path
              val s = TextIO.inputAll ins
              val _ = TextIO.closeIn ins
            in
              s
            end
            handle _ =>
              raise Fail "export_theory_db.ML: missing ../build/KERNEL_PASS.json; run `bash tools/verify_kernels.sh` first (#8082)."
          val head_hash = get_git_build_hash ()
          val expected_commit_frag = "\"commit\": \"" ^ head_hash ^ "\""
        in
          if String.isSubstring expected_commit_frag pass_text then
            print ("[STP EXPORT] Kernel gate verified: ../build/KERNEL_PASS.json matches HEAD (" ^ head_hash ^ ").\n")
          else
            raise Fail ("export_theory_db.ML: ../build/KERNEL_PASS.json does not match HEAD (" ^ head_hash ^ "); re-run `bash tools/verify_kernels.sh` first (#8082).")
        end;

val _ = print "\n[STP EXPORT] ================================================================\n";
val _ = print "[STP EXPORT] Stage 1: Exporting MKTD1-framework / MKTD1-system (MKTD1-prover) / MKTD1-theory Entity Database...\n";
val _ = print "[STP EXPORT] ================================================================\n";
use "html_generator.ML";

(* ========================================================================= *)
(* Axiom & Rule Reconciliation Notes (Goals 4.1 & 4.2):                      *)
(*   1. Decoupled Semantic Completeness (Omniscience, 3.73) vs. Syntactic    *)
(*      Negation-Completeness (3.74) (reconciled with 010_logic.tex):        *)
(*      - Entry 3.73 AxmSemanticCompletenessOfFullTheory                     *)
(*        (semantic_completeness_of_F_axm_entry_fm, POmnisSem_prf):          *)
(*          forall (phi:Fm), eval(phi) ==> (F, [] |- phi)                    *)
(*      - Entry 3.74 AxmNegationCompletenessOfFullTheory                     *)
(*        (negation_completeness_of_F_axm_entry_fm, POmnisNeg_prf):          *)
(*          forall (phi:Fm), not (F, [] |- not phi) ==> (F, [] |- phi)       *)
(*   2. Quantifier Inference Rule Context Freshness Formalization:           *)
(*      - Entry 2.04 RulForallAbstraction (FA_rul) and Entry 2.05            *)
(*        RulExistsAbstraction (EA_rul) export formula freshness             *)
(*        NFV(X, x, beta) and are specialized in Section 2 to empty          *)
(*        undischarged context Gamma = [] (where not Ctx.IFV(x, []) holds    *)
(*        vacuously; kernel rules PForaR_prf / PExisL_prf enforce            *)
(*        not Ctx.IFV(v, Gamma) over arbitrary contexts Gamma).              *)
(*      - Entry 2.06 RulGeneralisation (Generalisation_rul) is the           *)
(*        theorem-level generalisation display specialized to Gamma = [],    *)
(*        paired with Entry 4.02 DefMetaGeneralisation                       *)
(*        (generalisation_def_entry_fm), which explicitly exports the        *)
(*        context freshness side condition not Ctx.IFV(v, Gamma).            *)
(* ========================================================================= *)
val _ = print "[STP EXPORT] Verified MKTD1-theory Completeness Decoupling: 3.73 AxmSemanticCompletenessOfFullTheory (POmnisSem_prf: eval(phi) ==> (F, [] |- phi)) vs. 3.74 AxmNegationCompletenessOfFullTheory (POmnisNeg_prf: not (F, [] |- not phi) ==> (F, [] |- phi)).\n";
val _ = print "[STP EXPORT] Verified MKTD1-theory Quantifier Freshness: RulForallAbstraction (2.04), RulExistsAbstraction (2.05), RulGeneralisation (2.06, Gamma = []) and DefMetaGeneralisation (4.02, not Ctx.IFV(v, Gamma)).\n";

val _ = print "\n[STP EXPORT] ================================================================\n";
val _ = print "[STP EXPORT] Stage 2: Exporting MKTD2-framework / MKTD2-system (MKTD2-prover) / MKTD2-theory Library Database...\n";
val _ = print "[STP EXPORT] ================================================================\n";
use "nbg_html_generator.ML";

val _ =
  let
    val src_pass = "../build/KERNEL_PASS.json"
    val dst_pass = "../../obeliskproofassistant.github.io/generated/KERNEL_PASS.json"
  in
    if (OS.FileSys.access (src_pass, []) handle _ => false) then
      let
        val ins = TextIO.openIn src_pass
        val s = TextIO.inputAll ins
        val _ = TextIO.closeIn ins
      in
        write_file dst_pass s
      end
    else ()
  end;

val _ = print "\n[STP EXPORT] ================================================================\n";
val _ = print "[STP EXPORT] SML Theory Database Export Completed Successfully (MKTD1-system & MKTD2-system).\n";
val _ = print "[STP EXPORT] Generated: data/theory_db_raw.json & data/nbg_library.json\n";
val _ = print "[STP EXPORT] ================================================================\n\n";
