(**
  set_theory_prover/program/mktd2_classification.ML
  Which records and signature constants of the shared kernel belong to MKTD2
  (docs/models/mktd2_model.tex, GitLab #8231). Used by the strict report
  (tools/mktd2_strict_report.ML), by the page references (mktd3_symbol_references.ML: a record of
  MKTD2 has its page under MKTD2/) and by the MKTD2 outline (MKTD2_html_generator.ML).
  Loaded after verified_theorems.ML.
**)

structure MKTD2Classification =
struct
  open DependentSyntax DependentTypeChecker

  (* Strict: no parameters; Schema: type parameters (R5) or symbol parameters (R7), labelled
     "Schema" (operator 2026-12-09: "Axm" becomes "Axm Schema"); MKTD3 only, with the first
     violation. The records of the first three kinds are MKTD2 records (operator 2026-12-09). *)
  datatype membership = Strict | Schema | MKTD3Only of string

  fun classifyRecord (th : VerifiedTheorems.TheoremRecord) : membership =
    let
      val ctx = VerifiedTheorems.globalTheoremContext
      val (ps1, v1) = strictSchema ctx (#statement th)
      val (ps2, v2) = strictSchema ctx (#proofProgram th)
    in
      case v1 @ v2 of
        v :: _ => MKTD3Only v
      | [] => if null ps1 andalso null ps2 then Strict else Schema
    end
    handle TypeError msg => MKTD3Only ("unclassified: " ^ msg)

  (* computed once: the strict pass over every record takes a few seconds *)
  val table : (string * membership) list option ref = ref NONE
  fun all () =
    case !table of
      SOME t => t
    | NONE =>
        let val t = List.map (fn th => (#name th, classifyRecord th)) VerifiedTheorems.allTheorems
        in table := SOME t; t end

  fun membershipOf name =
    case List.find (fn (n, _) => n = name) (all ()) of
      SOME (_, m) => SOME m
    | NONE => NONE

  fun inMKTD2 name = case membershipOf name of SOME (MKTD3Only _) => false | SOME _ => true | NONE => false
  fun isSchema name = membershipOf name = SOME Schema

  (* a signature constant: strict (its type, possibly a schema), a type or type former, a symbol
     (R7), or not strict *)
  datatype constantClass = StrictConstant | TypeConstant | Symbol | NotStrict of string

  fun classifyConstant (ty : Term) : constantClass =
    let
      val ctx = VerifiedTheorems.globalTheoremContext
      fun stripTypeParams c (Pi (x, Universe i, b)) = stripTypeParams ((x, Universe i) :: c) b
        | stripTypeParams c t = (c, t)
      fun typeFormer c t =
        case DependentEval.eval [] t of
          Universe _ => true
        | Pi (x, d, b) => null (strictViolations c d) andalso typeFormer ((x, d) :: c) b
        | _ => false
      val (_, vs) = strictSchema ctx ty
      val (c, body) = stripTypeParams ctx ty
    in
      if null vs then StrictConstant
      else if typeFormer c body then TypeConstant
      else if symbolType c body then Symbol
      else NotStrict (hd vs)
    end
    handle TypeError msg => NotStrict ("unclassified: " ^ msg)

  (* [WHY] Membership is decided per record (statement and proof program); it does not look at
     the declarations a proof uses. The article (docs/models/mktd2_model.tex, open question (a))
     keeps the non-strict pst_funext as an MKTD2 rule for now; this list makes every such use
     visible (strict report) instead of hidden (2026-12-10). Records MKTD3 only, used by a
     record, are listed too. *)
  fun nonStrictUses (th : VerifiedTheorems.TheoremRecord) : (string * string) list =
    let
      fun why c =
        case membershipOf c of
          SOME (MKTD3Only v) => SOME (c, v)
        | SOME _ => NONE
        | NONE =>
            (case List.find (fn (n, _) => n = c) VerifiedTheorems.globalTheoremContext of
               SOME (_, ty) => (case classifyConstant ty of NotStrict v => SOME (c, v) | _ => NONE)
             | NONE => NONE)
      fun dedup [] = [] | dedup (x :: r) = x :: dedup (List.filter (fn y => y <> x) r)
    in
      List.mapPartial why (dedup (DependentEval.constsOf (#statement th) @
                                  DependentEval.constsOf (#proofProgram th)))
    end
end;
