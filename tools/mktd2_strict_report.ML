(**
  set_theory_prover/tools/mktd2_strict_report.ML
  Generates docs/generated/MKTD2_STRICT_REPORT.txt: which records and signature constants of the shared
  pedestal belong to MKTD2 (docs/reference/rules/mktd2_rules.tex, GitLab #8231). The classification is
  program/mktd2/mktd2_classification.ML; the site places the MKTD2 records under MKTD2/.

  Regenerate (from the repository root):
    poly -q --maxheap 1500 --use tools/mktd2_strict_report.ML </dev/null
**)

val _ = PolyML.use "program/shared/libs/unicodedefs.ML"; PolyML.use "program/shared/libs/system_names.ML";
val _ = PolyML.use "program/mktd3/pedestal/dependent_syntax.ML";
val _ = PolyML.use "program/mktd3/pedestal/dependent_substitution.ML";
val _ = PolyML.use "program/mktd3/pedestal/dependent_reduction.ML";
val _ = PolyML.use "program/mktd3/pedestal/dependent_definitions.ML";
val _ = PolyML.use "program/mktd3/pedestal/dependent_eval.ML";
val _ = PolyML.use "program/mktd3/pedestal/dependent_typechecker.ML";
val _ = PolyML.use "program/mktd3/library/verified_theorems.ML";
val _ = PolyML.use "program/mktd2/mktd2_classification.ML";

local
  open MKTD2Classification VerifiedTheorems
  (* [WHY] the lines are collected and written at the end: a run stopped by its time limit leaves the last report as it was *)
  val lines = ref ([] : string list)
  fun w s = lines := s :: !lines
  fun firstLine s = case String.fields (fn c => c = #"\n") s of l :: _ => l | [] => s
  val rows = List.map (fn th => (th, valOf (membershipOf (#name th)))) allTheorems
  fun count p = List.length (List.filter (fn (_, m) => p m) rows)
  val consts = List.map (fn (n, ty) => (n, classifyConstant ty)) globalTheoremContext
  fun countC p = List.length (List.filter (fn (_, c) => p c) consts)
  fun label Strict = nameMKTD2
    | label Schema = nameMKTD2 ^ " schema"
    | label (MKTD3Only why) = nameMKTD3 ^ " only -- " ^ firstLine why
in
  val _ = w "GENERATED FILE - do not edit by hand."
  val _ = w "Source: program/mktd3/library/verified_theorems.ML; classification: program/mktd2/mktd2_classification.ML; rules: docs/reference/rules/mktd2_rules.tex"
  val _ = w "Generator: tools/mktd2_strict_report.ML"
  val _ = w "Regenerate: cd /botworkspace/set_theory_prover && poly -q --maxheap 1500 --use tools/mktd2_strict_report.ML </dev/null"
  val _ = w ""
  val _ = w ("Records: " ^ Int.toString (List.length rows) ^
             "; " ^ nameMKTD2 ^ " records: " ^ Int.toString (count (fn MKTD3Only _ => false | _ => true)) ^
             " (ordinary: " ^ Int.toString (count (fn m => m = Strict)) ^
             "; schemata with type, predicate or operation metavariables: " ^ Int.toString (count (fn m => m = Schema)) ^
             "); " ^ nameMKTD3 ^ " only: " ^ Int.toString (count (fn MKTD3Only _ => true | _ => false)))
  val _ = w ("Signature constants: " ^ Int.toString (List.length consts) ^
             "; strict: " ^ Int.toString (countC (fn c => c = StrictConstant)) ^
             "; types and type formers: " ^ Int.toString (countC (fn c => c = TypeConstant)) ^
             "; symbols (R7): " ^ Int.toString (countC (fn c => c = Symbol)) ^
             "; not strict: " ^ Int.toString (countC (fn NotStrict _ => true | _ => false)))
  val _ = w ""
  val _ = w "== Records"
  val _ = List.app (fn (th, m) => w (Int.toString (#id th) ^ " " ^ #name th ^ ": " ^ label m)) rows
  val _ = w ""
  val _ = w "== Signature constants that are symbols (R7)"
  val _ = List.app (fn (n, c) => if c = Symbol then w n else ()) consts
  val _ = w ""
  val _ = w "== Signature constants with a non-strict declared type"
  val _ = List.app (fn (n, NotStrict why) => w (n ^ ": " ^ firstLine why) | _ => ()) consts
  val _ = w ""
  val _ = w ("== " ^ nameMKTD2 ^ " records that use a declaration or record outside " ^ nameMKTD2)
  val _ = List.app (fn (th, m) =>
            case m of MKTD3Only _ => ()
            | _ => List.app (fn (c, why) => w (#name th ^ " uses " ^ c ^ ": " ^ firstLine why)) (nonStrictUses th)) rows
  val _ = let val out = TextIO.openOut ("docs/generated/" ^ nameMKTD2 ^ "_STRICT_REPORT.txt")
          in List.app (fn s => TextIO.output (out, s ^ "\n")) (List.rev (!lines)); TextIO.closeOut out end
  val _ = print ("Wrote docs/generated/" ^ nameMKTD2 ^ "_STRICT_REPORT.txt\n")
end;
