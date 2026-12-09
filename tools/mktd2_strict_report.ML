(**
  set_theory_prover/tools/mktd2_strict_report.ML
  Generates docs/MKTD2_STRICT_REPORT.txt: which MKTD3 records satisfy the strict rules of MKTD2
  (docs/models/mktd2_model.tex, GitLab #8231, phase B3 report-only step). Nothing is moved.

  A record's statement and proof are checked by the strict pass (DependentTypeChecker.strictScheme)
  in the context the records are checked in. A signature constant is strict (its type is a strict
  type or scheme), a symbol (R7: its type is a symbol type such as Set : Class -> Prop, read as an
  MKTD1 symbol and used only applied), or not strict; the constants are listed separately.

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
      val kinds = List.map #2 (ps1 @ ps2)
    in
      if not (null vs) then ("MKTD3 only", SOME (hd vs))
      else if List.exists (fn k => k = "type") kinds then ("scheme with type parameters", NONE)
      else if null kinds then ("strict", NONE)
      else ("strict, symbol scheme", NONE)
    end
    handle TypeError msg => ("unclassified", SOME msg)
  val rows = List.map (fn th => (th, classify th)) allTheorems
  fun count k = List.length (List.filter (fn (_, (c, _)) => c = k) rows)
  (* leading type parameters (A : LargeType i) enter the context *)
  fun stripTypeParams c (Pi (x, Universe i, b)) = stripTypeParams ((x, Universe i) :: c) b
    | stripTypeParams c t = (c, t)
  (* a type former: Pi over strict domains ending in a sort *)
  fun typeFormer c t =
    case DependentEval.eval [] t of
      Universe _ => true
    | Pi (x, d, b) => null (strictViolations c d) andalso typeFormer ((x, d) :: c) b
    | _ => false
  fun constRow (name, ty) =
    let
      val (_, vs) = strictScheme ctx ty
      val (c, body) = stripTypeParams ctx ty
    in if null vs then (name, "strict", [])
       else if typeFormer c body then (name, "type", [])
       else if symbolType c body then (name, "symbol", [])
       else (name, "not strict", vs) end
    handle TypeError msg => (name, "not strict", ["unclassified: " ^ msg])
  val consts = List.map constRow ctx
  val badConsts = List.filter (fn (_, c, _) => c = "not strict") consts
  val symbols = List.filter (fn (_, c, _) => c = "symbol") consts
  val typeConsts = List.filter (fn (_, c, _) => c = "type") consts
  fun firstLine s = case String.fields (fn c => c = #"\n") s of l :: _ => l | [] => s
in
  val _ = w "GENERATED FILE - do not edit by hand."
  val _ = w ("Source: program/verified_theorems.ML (allTheorems, globalTheoremContext); rules: docs/models/mktd2_model.tex")
  val _ = w "Generator: tools/mktd2_strict_report.ML"
  val _ = w "Regenerate: cd /botworkspace/set_theory_prover && poly -q --maxheap 1500 --use tools/mktd2_strict_report.ML </dev/null"
  val _ = w ""
  val _ = w ("Records: " ^ Int.toString (List.length rows) ^
             "; strict: " ^ Int.toString (count "strict") ^
             "; strict, symbol scheme (R7): " ^ Int.toString (count "strict, symbol scheme") ^
             "; scheme with type parameters (R5, status pending): " ^ Int.toString (count "scheme with type parameters") ^
             "; " ^ nameMKTD3 ^ " only: " ^ Int.toString (count "MKTD3 only") ^
             "; unclassified: " ^ Int.toString (count "unclassified"))
  val _ = w ("Signature constants: " ^ Int.toString (List.length consts) ^
             "; strict: " ^ Int.toString (List.length consts - List.length symbols - List.length typeConsts - List.length badConsts) ^
             "; types and type formers (A type): " ^ Int.toString (List.length typeConsts) ^
             "; symbols (R7): " ^ Int.toString (List.length symbols) ^
             "; not strict: " ^ Int.toString (List.length badConsts))
  val _ = w ""
  val _ = w "== Records"
  val _ = List.app (fn (th, (c, why)) =>
            w (Int.toString (#id th) ^ " " ^ #name th ^ ": " ^ c ^
               (case why of SOME m => " -- " ^ firstLine m | NONE => ""))) rows
  val _ = w ""
  val _ = w "== Signature constants that are symbols (R7)"
  val _ = List.app (fn (n, _, _) => w n) symbols
  val _ = w ""
  val _ = w "== Signature constants with a non-strict declared type"
  val _ = List.app (fn (n, _, vs) => w (n ^ ": " ^ firstLine (hd vs))) badConsts
  val _ = TextIO.closeOut out
  val _ = print ("Wrote docs/" ^ nameMKTD2 ^ "_STRICT_REPORT.txt\n")
end;
