(* ========================================================================= *)
(* set_theory_prover/program/shared/html/export_common.ML                                *)
(* The pedestal-pass gate and the stage timer shared by the site exports       *)
(* export_NBGT.ML, export_BASE.ML and export_MKTD1A.ML to export_MKTD3.ML. The certificate of *)
(* the reports (PEDESTAL_PASS.json, REPORT_FINGERPRINT.json) covers the output *)
(* of all of them and is handled by tools/export_site.sh, which runs them.     *)
(* ========================================================================= *)

val _ =
  if (OS.FileSys.access ("shared/html/html_common.ML", []) handle _ => false) then ()
  else (OS.FileSys.chDir "program" handle _ => ());
use "shared/html/html_common.ML";

(* [WHY] 2026-12-08: four detached exports ran out of their 15 minutes with no clue where the
   time went; each stage now prints its elapsed wall-clock time. *)
val exportTimer = Timer.startRealTimer ();
fun exportMark what =
  print ("[STP EXPORT] " ^ what ^ " after " ^
         LargeInt.toString (Time.toSeconds (Timer.checkRealTimer exportTimer)) ^ " s\n");

(* ========================================================================= *)
(* Pedestal Pass Gate (#8082):                                                 *)
(* Ensures `bash tools/verify_pedestals.sh` passed on the current source tree  *)
(* before regenerating the site.                                             *)
(* Set OBELISK_SKIP_PEDESTAL_GATE=1 only when explicitly debugging generators. *)
(* ========================================================================= *)
(* [WHY] A commit hash alone does not identify uncommitted source bytes. The
   shared helper parses the stamp and checks both cleanliness and fingerprints. *)
val pedestalGateBypassed = OS.Process.getEnv "OBELISK_SKIP_PEDESTAL_GATE" = SOME "1";
(* [WHY] Reports never come from a selected (partial) check (tools/check_selected.sh). *)
val _ = case OS.Process.getEnv "OBELISK_CHECK_ONLY" of
          NONE => () | SOME "" => ()
        | SOME _ => (print "export: refusing to run with OBELISK_CHECK_ONLY set\n";
                     OS.Process.exit OS.Process.failure);
val _ =
  if pedestalGateBypassed then
    print "[STP EXPORT] WARNING: pedestal gate bypassed; no pass certificate will be published.\n"
  else if OS.Process.isSuccess (OS.Process.system "python3 ../tools/pedestal_pass.py validate") then
    print "[STP EXPORT] Pedestal gate verified against current HEAD and source contents.\n"
  else
    raise Fail "export: pedestal pass is missing or stale; commit sources and run `bash tools/verify_pedestals.sh`.";

fun exportBanner what =
  print ("\n[STP EXPORT] ================================================================\n" ^
         "[STP EXPORT] " ^ what ^ "\n" ^
         "[STP EXPORT] ================================================================\n");
