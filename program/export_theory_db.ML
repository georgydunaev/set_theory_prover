(* ========================================================================= *)

(* Dedicated SML Theory Database Exporter Utility                            *)
(* Exports structured theory database JSON records for both MKTD1-system     *)
(* (generated/theory_db.json) and MKTD3-system (generated/nbg_library.json) *)
(* SML ASTs without requiring Python or manual edits.                        *)
(* Fulfills User Directives #15, #17, and #19 (MKTD1 / MKTD3 taxonomy).      *)
(* Usage: cd set_theory_prover/program && poly -q --use export_theory_db.ML  *)
(* ========================================================================= *)

val _ =
  if (OS.FileSys.access ("html_common.ML", []) handle _ => false) then ()
  else (OS.FileSys.chDir "program" handle _ => ());
use "html_common.ML";

(* [WHY] 2026-12-08: four detached exports ran out of their 15 minutes with no clue where the
   time went; each stage now prints its elapsed wall-clock time. *)
val exportTimer = Timer.startRealTimer ();
fun exportMark what =
  print ("[STP EXPORT] " ^ what ^ " after " ^
         LargeInt.toString (Time.toSeconds (Timer.checkRealTimer exportTimer)) ^ " s\n");

(* ========================================================================= *)
(* Kernel Pass Gate (#8082):                                                 *)
(* Ensures `bash tools/verify_kernels.sh` passed on the current source tree  *)
(* before regenerating `obeliskproofassistant.github.io/generated/`.         *)
(* Set OBELISK_SKIP_KERNEL_GATE=1 only when explicitly debugging generators. *)
(* ========================================================================= *)
(* [WHY] A commit hash alone does not identify uncommitted source bytes. The
   shared helper parses the stamp and checks both cleanliness and fingerprints. *)
val kernelGateBypassed = OS.Process.getEnv "OBELISK_SKIP_KERNEL_GATE" = SOME "1";
(* [WHY] Reports never come from a selected (partial) check (tools/check_selected.sh). *)
val _ = case OS.Process.getEnv "OBELISK_CHECK_ONLY" of
          NONE => () | SOME "" => ()
        | SOME _ => (print "export_theory_db.ML refuses to run with OBELISK_CHECK_ONLY set\n";
                     OS.Process.exit OS.Process.failure);
val kernelPassDestination = OS.Path.concat
  (resolve_generated_out_dir "../../obeliskproofassistant.github.io/generated", "KERNEL_PASS.json");
(* [WHY] OBELISK_GEN_DIR is a filesystem path, never shell syntax. *)
fun kernelGateShellQuote s = "'" ^ String.translate
  (fn #"'" => "'\"'\"'" | c => String.str c) s ^ "'";
val _ =
  if kernelGateBypassed then
    print "[STP EXPORT] WARNING: kernel gate bypassed; no pass certificate will be published.\n"
  else if OS.Process.isSuccess (OS.Process.system "python3 ../tools/kernel_pass.py validate") then
    print "[STP EXPORT] Kernel gate verified against current HEAD and source contents.\n"
  else
    raise Fail "export_theory_db.ML: kernel pass is missing or stale; commit sources and run `bash tools/verify_kernels.sh`.";

(* [WHY] An interrupted export must not retain a certificate for older outputs. *)
val _ = if OS.FileSys.access (kernelPassDestination, []) then
          OS.FileSys.remove kernelPassDestination
        else ();

val reportStart = OS.FileSys.tmpName ();
fun reportCommand args =
  if OS.Process.isSuccess (OS.Process.system ("python3 ../tools/kernel_pass.py " ^ args)) then ()
  else raise Fail "Could not establish report provenance";
val _ = reportCommand ("export-start " ^ kernelGateShellQuote reportStart);

val _ = print "\n[STP EXPORT] ================================================================\n";
val _ = print ("[STP EXPORT] Stage 1: Exporting " ^ nameMKTD1 ^ "-framework / " ^ nameMKTD1 ^ "-system (" ^ nameMKTD1 ^ "-prover) / " ^ nameMKTD1 ^ "-theory Entity Database...\n");
val _ = print "[STP EXPORT] ================================================================\n";
use "html_generator.ML";
val _ = exportMark ("Stage 1 (kernel, library, " ^ nameMKTD1 ^ " pages) done");

(* Report every entry whose linked kernel witness does not prove exactly the entry formula. *)
val _ =
  List.app (fn (n, _) =>
      case check_witness n of
          WitnessDiffers =>
            (print ("[STP EXPORT] WITNESS-MISMATCH " ^ n ^ "\n");
             (case (raw_kernel_witness n, entry_formula n) of
                  (SOME th, SOME f) =>
                    (print ("    witness: " ^ Stmt.Expression.dStr dStr_init (Thm.Stmt_Expression th) ^ "\n");
                     print ("    entry:   " ^ Truth.Expression.dStr dStr_init f ^ "\n"))
                | _ => ()) handle _ => ())
        | _ => ()) entry_registry;

(* [WHY] 3.73 (semantic completeness) and 3.74 (negation completeness) of F are metatheorems
   that hold by the definition of F as the theory of the intended model (FACTBOOK section 2);
   they are not kernel rules, and this export prints no "verified" claim about them. *)

val _ = print "\n[STP EXPORT] ================================================================\n";
val _ = print ("[STP EXPORT] Stage 2: Exporting " ^ nameMKTD3 ^ "-framework / " ^ nameMKTD3 ^ "-system (" ^ nameMKTD3 ^ "-prover) / " ^ nameMKTD3 ^ "-theory Library Database...\n");
val _ = print "[STP EXPORT] ================================================================\n";
val _ = exportMark (nameMKTD1 ^ " witness check done");
use "nbg_html_generator.ML";
val _ = exportMark ("Stage 2 (" ^ nameMKTD3 ^ " pages) done");

(* Inspect the actual links after both outlines and their targets exist. *)
val _ = if OS.Process.isSuccess (OS.Process.system
  ("python3 ../tools/check_notation_links.py " ^ kernelGateShellQuote (OS.Path.dir kernelPassDestination)))
  then () else raise Fail "Generated notation links failed validation";

val _ = reportCommand ("record-reports " ^ kernelGateShellQuote reportStart ^ " " ^
                       kernelGateShellQuote (OS.Path.dir kernelPassDestination));
val _ = OS.FileSys.remove reportStart;

(* [WHY] Recheck after generation: a source edit during export invalidates its
   certificate. A debugging bypass must never copy an earlier success stamp. *)
val _ =
  if kernelGateBypassed then ()
  else if OS.Process.isSuccess (OS.Process.system
    ("python3 ../tools/kernel_pass.py publish-reports " ^ kernelGateShellQuote kernelPassDestination)) then ()
  else
    (if OS.FileSys.access (kernelPassDestination, []) then
       OS.FileSys.remove kernelPassDestination
     else ();
     raise Fail "export_theory_db.ML: sources changed during export; no pass certificate published.");

val _ = print "\n[STP EXPORT] ================================================================\n";
val _ = exportMark "Export finished";
val _ = print ("[STP EXPORT] SML Theory Database Export Completed Successfully (" ^ nameMKTD1 ^ "-system & " ^ nameMKTD3 ^ "-system).\n");
val _ = print "[STP EXPORT] Generated: generated/theory_db.json & generated/nbg_library.json\n";
val _ = print "[STP EXPORT] ================================================================\n\n";
