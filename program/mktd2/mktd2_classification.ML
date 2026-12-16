(**
  set_theory_prover/program/mktd2/mktd2_classification.ML
  Which records and signature constants of the shared kernel belong to MKTD2
  (docs/reference/rules/mktd2_rules.tex, GitLab #8231). Used by the strict report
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
      val ctx = VerifiedTheorems.citationContext th
      val (ps1, v1) = strictSchema ctx (#statement th)
      val (ps2, v2) = strictSchema ctx (#proofProgram th)
    in
      case v1 @ v2 of
        v :: _ => MKTD3Only v
      | [] => if null ps1 andalso null ps2 then Strict else Schema
    end
    handle TypeError msg => MKTD3Only ("unclassified: " ^ msg)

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

  fun dedup [] = [] | dedup (x :: r) = x :: dedup (List.filter (fn y => y <> x) r)
  fun usedNames (th : VerifiedTheorems.TheoremRecord) =
    dedup (DependentEval.constsOf (#statement th) @ DependentEval.constsOf (#proofProgram th))

  (* [WHY] #8233 (operator 2026-12-10): membership is closed under dependencies. The strict pass
     looks only at a record's own statement and proof program; a record whose proof uses a
     declaration that is not strict (pst_funext) or a record that is MKTD3 only is MKTD3 only
     itself, and the reason names what it uses. *)
  fun outsideUse (t : (string * membership) list) (th : VerifiedTheorems.TheoremRecord) =
    let
      fun why c =
        case List.find (fn (n, _) => n = c) t of
          SOME (_, MKTD3Only v) => SOME (c, v)
        | SOME _ => NONE
        | NONE =>
            (case List.find (fn (n, _) => n = c) VerifiedTheorems.globalTheoremContext of
               SOME (_, ty) => (case classifyConstant ty of NotStrict v => SOME (c, v) | _ => NONE)
             | NONE => NONE)
    in List.mapPartial why (usedNames th) end

  (* computed once: the strict pass over every record takes a few seconds *)
  val table : (string * membership) list option ref = ref NONE
  fun all () =
    case !table of
      SOME t => t
    | NONE =>
        let
          val records = VerifiedTheorems.allTheorems
          fun close t =
            let
              val t' = ListPair.map (fn (th, (n, m)) =>
                         case (m, outsideUse t th) of
                           (MKTD3Only _, _) => (n, m)
                         | (_, []) => (n, m)
                         | (_, (c, v) :: _) => (n, MKTD3Only ("uses " ^ c ^ ", outside " ^ nameMKTD2 ^ " (" ^ v ^ ")")))
                         (records, t)
            in if t' = t then t else close t' end
          val t = close (List.map (fn th => (#name th, classifyRecord th)) records)
        in table := SOME t; t end

  (* what an MKTD2 record uses outside MKTD2: empty for every record by the closure above; the
     strict report prints it as a check *)
  fun nonStrictUses th = outsideUse (all ()) th

  fun membershipOf name =
    case List.find (fn (n, _) => n = name) (all ()) of
      SOME (_, m) => SOME m
    | NONE => NONE

  fun inMKTD2 name = case membershipOf name of SOME (MKTD3Only _) => false | SOME _ => true | NONE => false
  (* [WHY] #8233: a kernel declaration without a record (axm_pair_set, pst_empty_set) is in MKTD2
     when its declared type is allowed there; MKTD2 then has its own page for it. *)
  fun declarationInMKTD2 name =
    case membershipOf name of
      SOME m => (case m of MKTD3Only _ => false | _ => true)
    | NONE =>
        (case List.find (fn (n, _) => n = name) VerifiedTheorems.globalTheoremContext of
           SOME (_, ty) => (case classifyConstant ty of NotStrict _ => false | _ => true)
         | NONE => false)
  fun isSchema name = membershipOf name = SOME Schema



end;
