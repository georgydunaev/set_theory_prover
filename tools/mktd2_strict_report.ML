(**
  set_theory_prover/tools/mktd2_strict_report.ML
  Generates docs/MKTD2_STRICT_REPORT.txt: which MKTD3 records satisfy the strict rules of MKTD2
  (docs/models/mktd2_model.tex, GitLab #8231, phase B3 report-only step). Nothing is moved.

  A record's statement and proof are checked by the strict pass (DependentTypeChecker.strictScheme)
  in the context the records are checked in. Signature constants are treated as symbols: their
  declared types are reported separately, because the design does not yet say how a symbol such as
  Set : Class -> Prop is read in MKTD2 (a question for the operator).

  Regenerate (from the repository root):
    poly -q --maxheap 1500 --use tools/mktd2_strict_report.ML </dev/null
**)

val _ = PolyML.use "program/libs/unicodedefs.ML"; PolyML.use "program/libs/system_names.ML";
val _ = PolyML.use "program/dependent_syntax.ML";
val _ = PolyML.use "program/dependent_eval.ML";
val _ = PolyML.use "program/dependent_typechecker.ML";
val _ = PolyML.use "program/verified_theorems.ML";

local
  open DependentSyntax DependentTypeChecker VerifiedTheorems
  val out = TextIO.openOut ("docs/" ^ nameMKTD2 ^ "_STRICT_REPORT.txt")
  fun w s = TextIO.output (out, s ^ "\n")
  val ctx = globalTheoremContext
  fun classify (th : TheoremRecord) =
    let
      val (ps1, v1) = strictScheme ctx (#statement th)
      val (ps2, v2) = strictScheme ctx (#proofProgram th)
      val vs = v1 @ v2
    in
      if not (null vs) then ("MKTD3 only", SOME (hd vs))
      else if null ps1 andalso null ps2 then ("strict", NONE)
      else ("strict as scheme", NONE)
    end
    handle TypeError msg => ("unclassified", SOME msg)
  val rows = List.map (fn th => (th, classify th)) allTheorems
  fun count k = List.length (List.filter (fn (_, (c, _)) => c = k) rows)
  fun constRow (name, ty) =
    let val (ps, vs) = strictScheme ctx ty
    in (name, ps, vs) end
    handle TypeError msg => (name, [], ["unclassified: " ^ msg])
  val consts = List.map constRow ctx
  val badConsts = List.filter (fn (_, _, vs) => not (null vs)) consts
  fun firstLine s = case String.fields (fn c => c = #"\n") s of l :: _ => l | [] => s
in
  val _ = w "GENERATED FILE - do not edit by hand."
  val _ = w ("Source: program/verified_theorems.ML (allTheorems, globalTheoremContext); rules: docs/models/mktd2_model.tex")
  val _ = w "Generator: tools/mktd2_strict_report.ML"
  val _ = w "Regenerate: cd /botworkspace/set_theory_prover && poly -q --maxheap 1500 --use tools/mktd2_strict_report.ML </dev/null"
  val _ = w ""
  val _ = w ("Records: " ^ Int.toString (List.length rows) ^
             "; strict: " ^ Int.toString (count "strict") ^
             "; strict as scheme: " ^ Int.toString (count "strict as scheme") ^
             "; " ^ nameMKTD3 ^ " only: " ^ Int.toString (count "MKTD3 only") ^
             "; unclassified: " ^ Int.toString (count "unclassified"))
  val _ = w ("Signature constants whose declared type is not strict (read as symbols, see the header): " ^
             Int.toString (List.length badConsts) ^ " of " ^ Int.toString (List.length consts))
  val _ = w ""
  val _ = w "== Records"
  val _ = List.app (fn (th, (c, why)) =>
            w (Int.toString (#id th) ^ " " ^ #name th ^ ": " ^ c ^
               (case why of SOME m => " -- " ^ firstLine m | NONE => ""))) rows
  val _ = w ""
  val _ = w "== Signature constants with a non-strict declared type"
  val _ = List.app (fn (n, _, vs) => w (n ^ ": " ^ firstLine (hd vs))) badConsts
  val _ = TextIO.closeOut out
  val _ = print ("Wrote docs/" ^ nameMKTD2 ^ "_STRICT_REPORT.txt\n")
end;
