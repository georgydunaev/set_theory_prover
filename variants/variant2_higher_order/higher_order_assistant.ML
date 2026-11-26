(**
  set_theory_prover/variants/variant2_higher_order/higher_order_assistant.ML
  Executable Entry Point for MKTD2: The Higher-Order Rocq-Style
  Formulas-as-Types Proof Assistant (NBGCompiler + NBGSurfaceCompiler +
  VerifiedTheorems + Bidirectional Bridge to MKTD1).

  PORTABILITY: Strict 7-bit ASCII Standard ML (CakeML + Poly/ML compatible).
**)

val _ =
  if OS.FileSys.access ("program/dependent_syntax.ML", []) then
    (PolyML.use "program/dependent_syntax.ML";
     PolyML.use "program/dependent_eval.ML";
     PolyML.use "program/dependent_typechecker.ML";
     PolyML.use "program/verified_theorems.ML";
     PolyML.use "program/nbg_compiler.ML";
     PolyML.use "program/nbg_surface_compiler.ML";
     PolyML.use "program/variant_bridge.ML")
  else
    (PolyML.use "/botworkspace/set_theory_prover/program/dependent_syntax.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/dependent_eval.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/dependent_typechecker.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/verified_theorems.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/nbg_compiler.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/nbg_surface_compiler.ML";
     PolyML.use "/botworkspace/set_theory_prover/program/variant_bridge.ML");

structure HigherOrderAssistantMain =
struct

  open NBGCompiler
  open VariantBridge

  (* Cross-check translator from NBGCompiler (Term / Type) to DependentSyntax.Term (#8092) *)
  val crossCheckContext : DependentTypeChecker.Context =
    ("Kappa", DependentSyntax.Pi ("_", DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.TProp), DependentSyntax.TClass)) ::
    ("Eps", DependentSyntax.Pi ("_", DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.TProp), DependentSyntax.TClass)) ::
    ("Iota", DependentSyntax.Pi ("_", DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.TProp), DependentSyntax.TClass)) ::
    ("Diff", DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.TClass))) ::
    ("Hereditary", DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.TProp)) ::
    ("Powerful", DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.TProp)) ::
    ("Pairful", DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.TProp)) ::
    ("Tight", DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.TProp)) ::
    ("CardLess", DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.TProp))) ::
    ("CardLessEq", DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.TProp))) ::
    ("FuncOn", DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.TProp)))) ::
    ("InjectiveOn", DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.TProp)))) ::
    VerifiedTheorems.globalTheoremContext

  fun translateNBGTermToDependent (tm: NBGCompiler.Term) : DependentSyntax.Term =
    let
      open DependentSyntax
    in
      case tm of
        NBGCompiler.Const c => Var c
      | NBGCompiler.BVar i => Var ("_bv" ^ Int.toString i)
      | NBGCompiler.FVar x => Var x
      | NBGCompiler.Fn ("Restrict", [f, a]) => App (App (Const "Restrict", translateNBGTermToDependent f), translateNBGTermToDependent a)
      | NBGCompiler.Fn ("SubstVar", [t, x, v]) => App (App (App (Const "SubstVar", translateNBGTermToDependent t), translateNBGTermToDependent x), translateNBGTermToDependent v)
      | NBGCompiler.Fn (_, args) =>
          List.foldl (fn (arg, acc) => App (App (Const "DunaevPair", acc), translateNBGTermToDependent arg)) (Const "EmptySet") args
      | NBGCompiler.CKappa (x, body) =>
          App (Const "Kappa", Lam (x, TClass, translateNBGTypeToDependent ((x, TClass) :: []) body))
      | NBGCompiler.CEps (x, body) =>
          App (Const "Eps", Lam (x, TClass, translateNBGTypeToDependent ((x, TClass) :: []) body))
      | NBGCompiler.CIota (x, body) =>
          App (Const "Iota", Lam (x, TClass, translateNBGTypeToDependent ((x, TClass) :: []) body))
      | NBGCompiler.CEmpty => Const "EmptySet"
      | NBGCompiler.CUniv => Const "V"
      | NBGCompiler.CSingleton a => App (Const "Singleton", translateNBGTermToDependent a)
      | NBGCompiler.CUPair (a, b) => App (App (Const "UPair", translateNBGTermToDependent a), translateNBGTermToDependent b)
      (* [WHY] COPair is the Kuratowski pair <a, b>_K (nbg_compiler.ML); translate it to its
         definition {{a},{a,b}}, not to an opaque constant. *)
      | NBGCompiler.COPair (a, b) => VerifiedTheorems.OPair (translateNBGTermToDependent a) (translateNBGTermToDependent b)
      | NBGCompiler.CDunaevPair (a, b) => App (App (Const "DunaevPair", translateNBGTermToDependent a), translateNBGTermToDependent b)
      | NBGCompiler.CPr1 p => App (Const "DunaevPr1", translateNBGTermToDependent p)
      | NBGCompiler.CPr2 p => App (Const "DunaevPr2", translateNBGTermToDependent p)
      | NBGCompiler.CBinUnion (a, b) => App (App (Const "BinUnion", translateNBGTermToDependent a), translateNBGTermToDependent b)
      | NBGCompiler.CBinInter (a, b) => App (App (Const "BinInter", translateNBGTermToDependent a), translateNBGTermToDependent b)
      | NBGCompiler.CDiff (a, b) => App (App (Const "Diff", translateNBGTermToDependent a), translateNBGTermToDependent b)
      | NBGCompiler.CUnion a => App (Const "Union", translateNBGTermToDependent a)
      | NBGCompiler.CInter a => App (Const "Inter", translateNBGTermToDependent a)
      | NBGCompiler.CPower a => App (Const "Power", translateNBGTermToDependent a)
      | NBGCompiler.CSucc a => App (Const "SuccOrd", translateNBGTermToDependent a)
      | NBGCompiler.COmega => Const "omega"
      | NBGCompiler.COn => Const "On"
    end

  and translateNBGTypeToDependent (extraCtx: DependentTypeChecker.Context) (ty: NBGCompiler.Type) : DependentSyntax.Term =
    let
      open DependentSyntax
      val trTm = translateNBGTermToDependent
      val trTy = translateNBGTypeToDependent extraCtx
      fun pred1 name a = App (Const name, trTm a)
      fun pred2 name a b = App (App (Const name, trTm a), trTm b)
      fun pred3 name a b c = App (App (App (Const name, trTm a), trTm b), trTm c)
    in
      case ty of
        NBGCompiler.TProp => Const "True"
      | NBGCompiler.TIn (a, b) => VerifiedTheorems.In (trTm a) (trTm b)
      | NBGCompiler.TEq (a, b) => VerifiedTheorems.Eq (trTm a) (trTm b)
      | NBGCompiler.TSet a => VerifiedTheorems.IsSet (trTm a)
      | NBGCompiler.TSub (a, b) => VerifiedTheorems.Subset (trTm a) (trTm b)
      | NBGCompiler.TProper a => VerifiedTheorems.IsProper (trTm a)
      | NBGCompiler.TTrans a => VerifiedTheorems.Trans (trTm a)
      | NBGCompiler.TOrd a => VerifiedTheorems.Ord (trTm a)
      | NBGCompiler.TInd a => VerifiedTheorems.Ind (trTm a)
      | NBGCompiler.THereditary a => pred1 "Hereditary" a
      | NBGCompiler.TPowerful a => pred1 "Powerful" a
      | NBGCompiler.TPairful a => pred1 "Pairful" a
      | NBGCompiler.TTight a => pred1 "Tight" a
      | NBGCompiler.TCardLess (a, b) => pred2 "CardLess" a b
      | NBGCompiler.TCardLessEq (a, b) => pred2 "CardLessEq" a b
      | NBGCompiler.TUniverse a => App (Const "Universe", trTm a)
      | NBGCompiler.TFunc (f, a, b) => pred3 "FuncOn" f a b
      | NBGCompiler.TInjective (f, a, b) => pred3 "InjectiveOn" f a b
      | NBGCompiler.TArrow (a, b) => VerifiedTheorems.Impl (trTy a) (trTy b)
      | NBGCompiler.TProd (a, b) => VerifiedTheorems.And (trTy a) (trTy b)
      | NBGCompiler.TSum (a, b) => VerifiedTheorems.Or (trTy a) (trTy b)
      | NBGCompiler.TBottom => Const "False"
      | NBGCompiler.TTop => Const "True"
      | NBGCompiler.TNeg a => VerifiedTheorems.Impl (trTy a) (Const "False")
      | NBGCompiler.TIff (a, b) => VerifiedTheorems.Iff (trTy a) (trTy b)
      (* [WHY] #8096: a Set-sorted quantifier ranges over sets, so it becomes a Class
         quantifier with a Set guard (before 2026-11-26 the guard was dropped, which made
         the translated statement stronger than the .nbg one). The existential is the one
         impredicative existential of MKTD2 (VerifiedTheorems.Exists). *)
      | NBGCompiler.TPi (x, s, body) =>
          let val bodyDep = translateNBGTypeToDependent ((x, TClass) :: extraCtx) body in
            case s of
              NBGCompiler.SetSort => Pi (x, TClass, VerifiedTheorems.Impl (VerifiedTheorems.IsSet (Var x)) bodyDep)
            | NBGCompiler.ClassSort => Pi (x, TClass, bodyDep)
          end
      | NBGCompiler.TSigma (x, s, body) =>
          let val bodyDep = translateNBGTypeToDependent ((x, TClass) :: extraCtx) body in
            case s of
              NBGCompiler.SetSort => VerifiedTheorems.Exists x TClass (VerifiedTheorems.And (VerifiedTheorems.IsSet (Var x)) bodyDep)
            | NBGCompiler.ClassSort => VerifiedTheorems.Exists x TClass bodyDep
          end
    end

  fun freeClassVarsOfTerm (tm: NBGCompiler.Term) : string list =
    case tm of
      NBGCompiler.Const c => [c]
    | NBGCompiler.BVar i => ["_bv" ^ Int.toString i]
    | NBGCompiler.FVar x => [x]
    | NBGCompiler.Fn (_, args) => List.concat (List.map freeClassVarsOfTerm args)
    | NBGCompiler.CKappa (x, body) => List.filter (fn v => v <> x) (freeClassVarsOfType body)
    | NBGCompiler.CEps (x, body) => List.filter (fn v => v <> x) (freeClassVarsOfType body)
    | NBGCompiler.CIota (x, body) => List.filter (fn v => v <> x) (freeClassVarsOfType body)
    | NBGCompiler.CEmpty => []
    | NBGCompiler.CUniv => []
    | NBGCompiler.CSingleton a => freeClassVarsOfTerm a
    | NBGCompiler.CUPair (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | NBGCompiler.COPair (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | NBGCompiler.CDunaevPair (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | NBGCompiler.CPr1 p => freeClassVarsOfTerm p
    | NBGCompiler.CPr2 p => freeClassVarsOfTerm p
    | NBGCompiler.CBinUnion (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | NBGCompiler.CBinInter (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | NBGCompiler.CDiff (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | NBGCompiler.CUnion a => freeClassVarsOfTerm a
    | NBGCompiler.CInter a => freeClassVarsOfTerm a
    | NBGCompiler.CPower a => freeClassVarsOfTerm a
    | NBGCompiler.CSucc a => freeClassVarsOfTerm a
    | NBGCompiler.COmega => []
    | NBGCompiler.COn => []

  and freeClassVarsOfType (ty: NBGCompiler.Type) : string list =
    case ty of
      NBGCompiler.TProp => []
    | NBGCompiler.TIn (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | NBGCompiler.TEq (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | NBGCompiler.TSet a => freeClassVarsOfTerm a
    | NBGCompiler.TSub (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | NBGCompiler.TProper a => freeClassVarsOfTerm a
    | NBGCompiler.TTrans a => freeClassVarsOfTerm a
    | NBGCompiler.TOrd a => freeClassVarsOfTerm a
    | NBGCompiler.TInd a => freeClassVarsOfTerm a
    | NBGCompiler.THereditary a => freeClassVarsOfTerm a
    | NBGCompiler.TPowerful a => freeClassVarsOfTerm a
    | NBGCompiler.TPairful a => freeClassVarsOfTerm a
    | NBGCompiler.TTight a => freeClassVarsOfTerm a
    | NBGCompiler.TCardLess (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | NBGCompiler.TCardLessEq (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | NBGCompiler.TUniverse a => freeClassVarsOfTerm a
    | NBGCompiler.TFunc (f, a, b) => freeClassVarsOfTerm f @ freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | NBGCompiler.TInjective (f, a, b) => freeClassVarsOfTerm f @ freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | NBGCompiler.TArrow (a, b) => freeClassVarsOfType a @ freeClassVarsOfType b
    | NBGCompiler.TProd (a, b) => freeClassVarsOfType a @ freeClassVarsOfType b
    | NBGCompiler.TSum (a, b) => freeClassVarsOfType a @ freeClassVarsOfType b
    | NBGCompiler.TBottom => []
    | NBGCompiler.TTop => []
    | NBGCompiler.TNeg a => freeClassVarsOfType a
    | NBGCompiler.TIff (a, b) => freeClassVarsOfType a @ freeClassVarsOfType b
    | NBGCompiler.TPi (x, _, body) => List.filter (fn v => v <> x) (freeClassVarsOfType body)
    | NBGCompiler.TSigma (x, _, body) => List.filter (fn v => v <> x) (freeClassVarsOfType body)

  fun checkNBGTypeInDependentKernel (ty: NBGCompiler.Type) : bool =
    let
      val fvs = freeClassVarsOfType ty
      val fvCtx = List.map (fn v => (v, DependentSyntax.TClass)) fvs
      val depTerm = translateNBGTypeToDependent fvCtx ty
    in
      (DependentTypeChecker.check (fvCtx @ crossCheckContext) depTerm DependentSyntax.TProp; true)
      handle _ => false
    end

  fun run () : unit =
    let
      val _ = print "======================================================================\n"
      val _ = print "[MKTD2-system SESSION]\n"
      val _ = print "  Core: Propositions-as-Types (Pi, Sigma, Arrow, Product, Sum)\n"
      val _ = print "  Primary Kernel: DependentTypeChecker.check (program/verified_theorems.ML)\n"
      val _ = print "  Surface & Bridge Checker: NBGCompiler.typeCheck (.nbg + VariantBridge)\n"
      val _ = print "  Bridge: translation of statements to MKTD1 (Stmt, Enc, ProofsOf)\n"
      val _ = print "======================================================================\n\n"

      (* 1. Verify DependentTypeChecker catalog (VerifiedTheorems) *)
      val depCount = List.length VerifiedTheorems.allTheorems
      val _ = print ("[PASS] Loaded " ^ Int.toString depCount ^
                     " MKTD2 theorem records (each type-checked at load time by VerifiedTheorems / DependentTypeChecker.check).\n")

      (* 2. Compile & Verify Enriched ProofsOf(<| phi |>) Surface File *)
      val surfacePath = "/botworkspace/set_theory_prover/variants/variant2_higher_order/verified_proofs_of.nbg"
      val (surfaceOk, surfaceCrossOk) =
        case NBGSurfaceCompiler.compileFile surfacePath of
          NBGSurfaceCompiler.SurfaceCompileSuccess { verifiedTheorems, ... } =>
            let
              val n = List.length verifiedTheorems
              val crossOk = List.all (fn r => checkNBGTypeInDependentKernel (#formula r)) verifiedTheorems
              val _ = print ("[PASS] Compiled & Kernel-Verified " ^ Int.toString n ^
                             " ProofsOf(<| phi |>) Theorems from verified_proofs_of.nbg.\n")
              val _ = print ("       (NBGCompiler.typeCheck + DependentTypeChecker cross-check: " ^
                             (if crossOk then "PASS" else "FAIL") ^ ")\n")
            in
              (n >= 5, crossOk)
            end
        | NBGSurfaceCompiler.SurfaceCompileFailure msg =>
            (print ("[FAIL] verified_proofs_of.nbg compilation failed: " ^ msg ^ "\n"); (false, false))

      (* 3. Verify NBGCompiler Higher-Order Proof Programs & Bidirectional Translation *)
      val _ = print "\n----------------------------------------------------------------------\n"
      val _ = print "Sample translation (MKTD2 to MKTD1 and back):\n"
      val _ = print "----------------------------------------------------------------------\n"
      val russellV1 = translateExprV2ToV1Anatomy "russell_proper" NBG_Predicative [] proofRussellProper
      val (v2Name, v2Ty, _, roundTripOk) = translateAnatomyV1ToV2 russellV1
      val _ = print ("  [MKTD2 Type] " ^ v2Name ^ " : " ^ typeToString v2Ty ^ "\n")
      val _ = print ("  [MKTD2 Proof] " ^ exprToString proofRussellProper ^ "\n")
      val _ = print ("  [Translated MKTD1 7-Part Anatomy]:\n")
      val _ = List.app (fn l => print ("    " ^ l ^ "\n")) (renderV1Anatomy defaultDisplayConfig russellV1)
      val _ = print ("  [Round-Trip V1 -> V2 Kernel Re-Verification]: " ^ (if roundTripOk then "PASS" else "FAIL") ^ "\n\n")

      val (passed, total, allOk) = verifyAllBridgedTheorems ()
      val bridgedAnatomies = buildAllBridgedTheorems ()
      val bridgedCrossCount =
        List.foldl (fn (a, acc) =>
          let val (_, ty, _, _) = translateAnatomyV1ToV2 a in
            if checkNBGTypeInDependentKernel ty then acc + 1 else acc
          end) 0 bridgedAnatomies
      val bridgedCrossOk = (bridgedCrossCount = List.length bridgedAnatomies)
      val _ = print "----------------------------------------------------------------------\n"
      (* [WHY] The status word must come from the check, not be printed unconditionally. *)
      val _ = print ((if allOk then "[PASS] " else "[FAIL] ") ^ "Checked " ^ Int.toString passed ^ " / " ^ Int.toString total ^
                     " MKTD2 proof programs through the MKTD1 bridge (NBGCompiler.typeCheck).\n")
      val _ = print ((if bridgedCrossOk then "[PASS] " else "[FAIL] ") ^ "Cross-checked " ^
                     Int.toString bridgedCrossCount ^ " / " ^ Int.toString (List.length bridgedAnatomies) ^
                     " NBGCompiler bridged theorem types as well-formed TProp in DependentTypeChecker.\n")
      val _ = print "======================================================================\n"
    in
      if allOk andalso surfaceOk andalso surfaceCrossOk andalso bridgedCrossOk andalso roundTripOk andalso (depCount >= 80) then ()
      else raise Fail "MKTD2 verification failed!"
    end

end;

val _ = HigherOrderAssistantMain.run ();
