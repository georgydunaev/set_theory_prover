(**
  set_theory_prover/program/mktd3/theories/export_theory_file.ML
  PLAN 11 step 1 (docs/want/plans/PLAN_11_THEORY_FILES.md): print every record of
  VerifiedTheorems.allTheorems as a theory-file block, in the order of the list.
  Run by tools/mktd3_theory_export.sh (from program/); the output path is $OBELISK_THEORY_EXPORT.

  [WHY] The text of a term is DependentSyntax.termToString, the printer of the pedestal AST, so the
  export has no notation of its own; the reader of step 2 is checked against it (parse . print = id).
  The records are loaded, and so checked by the pedestal, before anything is printed.
**)

val _ = use "shared/libs/unicodedefs.ML";
val _ = use "shared/libs/system_names.ML";
val _ = use "shared/libs/check_selection.ML";
val _ = use "mktd3/pedestal/dependent_syntax.ML";
val _ = use "mktd3/pedestal/dependent_substitution.ML";
val _ = use "mktd3/pedestal/dependent_reduction.ML";
val _ = use "mktd3/pedestal/dependent_definitions.ML";
val _ = use "mktd3/pedestal/dependent_eval.ML";
val _ = use "mktd3/pedestal/dependent_typechecker.ML";
val _ = use "mktd3/library/verified_theorems.ML";

structure TheoryFileExport =
struct
  fun block (r : VerifiedTheorems.TheoremRecord) : string =
    "Thm " ^ #name r ^ " : " ^ DependentSyntax.termToString (#statement r) ^ "\n" ^
    "  := " ^ DependentSyntax.termToString (#proofProgram r) ^ ";\n"

  val header =
    "# GENERATED FILE - do not edit by hand.\n" ^
    "# Generator: program/mktd3/theories/export_theory_file.ML (PLAN 11 step 1).\n" ^
    "# Regenerate: bash tools/mktd3_theory_export.sh [PATH]; check: bash tools/mktd3_theory_export.sh --check\n" ^
    "# The records of VerifiedTheorems.allTheorems in list order; terms printed by\n" ^
    "# DependentSyntax.termToString.\n"

  fun write (path : string) : unit =
    let
      val os = TextIO.openOut path
    in
      TextIO.output (os, header);
      List.app (fn r => TextIO.output (os, "\n" ^ block r)) VerifiedTheorems.allTheorems;
      TextIO.closeOut os
    end
end;

val _ =
  case OS.Process.getEnv "OBELISK_THEORY_EXPORT" of
      SOME path =>
        (TheoryFileExport.write path;
         print ("THEORY_EXPORT_WRITTEN " ^ path ^ " " ^
                Int.toString (length VerifiedTheorems.allTheorems) ^ "\n"))
    | NONE => print "OBELISK_THEORY_EXPORT is not set\n";
