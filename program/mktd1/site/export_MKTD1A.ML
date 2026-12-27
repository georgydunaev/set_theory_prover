(* ========================================================================= *)
(* set_theory_prover/program/mktd1/site/export_MKTD1A.ML: the MKTD1A site export.         *)
(* Pages under MKTD1A/ (and the symbol pages MKTD1A shares with MKTD3), data   *)
(* files theory_db.json, MKTD1A_entries.*, MKTD1A_outline.txt in generated/.   *)
(* Usage: cd set_theory_prover/program && poly -q --maxheap 3300 --use mktd1/site/export_MKTD1A.ML *)
(* All exports with the report certificate: bash tools/export_site.sh        *)
(* ========================================================================= *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameMKTD1A ^ " (pedestal, library, pages)");
use "mktd1/site/MKTD1A_html_generator.ML";
val _ = exportMark (nameMKTD1A ^ " pages done");

(* Report every entry whose linked pedestal witness does not prove exactly the entry formula. *)
val _ =
  List.app (fn (n, _) =>
      case check_witness n of
          WitnessDiffers =>
            (print ("[STP EXPORT] WITNESS-MISMATCH " ^ n ^ "\n");
             (case (raw_pedestal_witness n, entry_formula n) of
                  (SOME th, SOME f) =>
                    (print ("    witness: " ^ Stmt.Expression.dStr dStr_init (Thm.Stmt_Expression th) ^ "\n");
                     print ("    entry:   " ^ Truth.Expression.dStr dStr_init f ^ "\n"))
                | _ => ()) handle _ => ())
        | _ => ()) entry_registry;

(* [WHY] stm_semantic_completeness_of_full_theory (semantic completeness) and stm_negation_completeness_of_full_theory (negation completeness) of F are metatheorems
   that hold by the definition of F as the theory of the intended model (FACTBOOK section 2);
   they are not pedestal rules, and this export prints no "verified" claim about them. *)

val _ = exportMark (nameMKTD1A ^ " witness check done");
