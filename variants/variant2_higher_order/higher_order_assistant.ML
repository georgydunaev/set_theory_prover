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
      (* [WHY] #8096: a function symbol applied to arguments is that application. Before
         2026-11-26 the symbol was dropped and the arguments folded into Dunaev pairs, so
         F(a) (ValOf) and every other function symbol translated to the same pair term. *)
      | NBGCompiler.Fn (f, args) =>
          let
            val head =
              if List.exists (fn (n, _) => n = f) crossCheckContext then Const f else Var f
          in
            List.foldl (fn (arg, acc) => App (acc, translateNBGTermToDependent arg)) head args
          end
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

  (* =========================================================================
     #8096 step 1: elaborate NBGCompiler proof terms (Expr) into DependentSyntax terms
     checked by DependentTypeChecker, the one MKTD2 kernel. A Set-sorted binder becomes a
     Class binder plus a hypothesis hset_x : Set x; every place where NBGCompiler accepts a
     term as a set without proof (isKnownSetTerm) needs an explicit proof here (setProof).
     ========================================================================= *)
  exception Elab of string

  local
    open DependentSyntax
    structure N = NBGCompiler
    val trTm = translateNBGTermToDependent
    fun trTy ty = translateNBGTypeToDependent [] ty
    fun hset x = "hset_" ^ x
    fun lookupS (sctx, x) = case List.find (fn (k, _) => k = x) sctx of SOME (_, s) => SOME s | NONE => NONE
    fun eqT (a, b) = N.alphaEqTerm (a, b)
    (* Set x unfolds to exists Y. x in Y: heredity is an existential introduction *)
    fun heredity (x: N.Term) (y: N.Term) (p: Term) : Term =
      VerifiedTheorems.ExIntro ("Y", TClass, VerifiedTheorems.In (trTm x) (Var "Y")) (trTm y) p
    (* a hypothesis p : hTy that proves Set t *)
    fun fromHyp (p: Term) (hTy: N.Type) (t: N.Term) : Term option =
      case hTy of
        N.TSet s => if eqT (t, s) then SOME p else NONE
      | N.TIn (s, y) => if eqT (t, s) then SOME (heredity s y p) else NONE
      | N.TProd (a, b) =>
          (case fromHyp (Fst p) a t of SOME q => SOME q | NONE => fromHyp (Snd p) b t)
      | _ => NONE
    fun setProof (sctx: N.SortContext) (ctx: N.Context) (t: N.Term) : Term =
      case List.foldl (fn ((h, hTy), acc) => case acc of SOME _ => acc | NONE => fromHyp (Var h) hTy t) NONE ctx of
        SOME p => p
      | NONE =>
          (case t of
             N.CEmpty => Const "ax_empty_set"
           | N.COmega => Const "plan_omega_set"
           | N.FVar v =>
               (case lookupS (sctx, v) of
                  SOME N.SetSort => Var (hset v)
                | _ => raise Elab ("no proof that " ^ v ^ " is a set"))
           | N.CPower a => App (App (Const "plan_exponent", trTm a), setProof sctx ctx a)
           | _ => raise Elab ("no explicit proof that " ^ N.termToString t ^ " is a set"))
    (* [WHY] DependentTypeChecker's eliminators (Fst, Snd, application) need the head shape
       syntactically; NBGCompiler reaches it by its own unfolding. Where the .nbg type is not
       already a product/arrow, state the unfolded type with a typed let, which the checker
       verifies by conversion. *)
    fun asShape (ty: N.Type) (t: Term) : Term =
      case ty of
        N.TProd _ => t
      | N.TIff _ => t
      | N.TArrow _ => t
      | N.TNeg _ => t
      | N.TPi _ => t
      | _ => Let ("_u", translateNBGTypeToDependent [] (N.unfoldType ty), t, Var "_u")
    fun orInl (l: Term, r: Term) (a: Term) : Term =
      Lam ("_Ci", TProp, Lam ("_f", Pi ("_", l, Var "_Ci"), Lam ("_g", Pi ("_", r, Var "_Ci"), App (Var "_f", a))))
    fun orInr (l: Term, r: Term) (b: Term) : Term =
      Lam ("_Ci", TProp, Lam ("_f", Pi ("_", l, Var "_Ci"), Lam ("_g", Pi ("_", r, Var "_Ci"), App (Var "_g", b))))
  in
    fun elab (lvl: N.TheoryLevel) (sctx: N.SortContext) (ctx: N.Context) (e: N.Expr) : Term =
      let
        val tyOf = N.typeCheckWithSortAndTheory lvl sctx ctx
        val el = elab lvl sctx ctx
      in
        case e of
          N.EVar h => Var h
        | N.EAxiom ("ax_extensionality", _) =>
            (* NBG extensionality needs agreement only on sets; it follows from the MKTD2 axiom
               (agreement on all classes) because a member of X or Y is a set (heredity). *)
            let
              fun inT a b = VerifiedTheorems.In a b
              val hTy = translateNBGTypeToDependent [("X", TClass), ("Y", TClass)]
                          (N.TPi ("z", N.SetSort,
                             N.TProd (N.TArrow (N.TIn (N.FVar "z", N.FVar "X"), N.TIn (N.FVar "z", N.FVar "Y")),
                                      N.TArrow (N.TIn (N.FVar "z", N.FVar "Y"), N.TIn (N.FVar "z", N.FVar "X")))))
              fun setOf z c a = heredity (N.FVar z) (N.FVar c) a
              val agreeAll =
                Lam ("z", TClass,
                  Pair (Lam ("_a", inT (Var "z") (Var "X"),
                          App (Fst (App (App (Var "_hx", Var "z"), setOf "z" "X" (Var "_a"))), Var "_a")),
                        Lam ("_b", inT (Var "z") (Var "Y"),
                          App (Snd (App (App (Var "_hx", Var "z"), setOf "z" "Y" (Var "_b"))), Var "_b"))))
            in
              Lam ("X", TClass, Lam ("Y", TClass, Lam ("_hx", hTy,
                App (App (App (Const "ax_extensionality", Var "X"), Var "Y"), agreeAll))))
            end
        | N.EAxiom (n, _) => Const n
        | N.EUnit => Lam ("P", TProp, Lam ("h", Var "P", Var "h"))
        | N.ELam (h, ty, b) => Lam (h, trTy ty, elab lvl sctx ((h, ty) :: ctx) b)
        | N.EApp (f, a) => App (asShape (tyOf f) (el f), el a)
        | N.EPair (a, b) => Pair (el a, el b)
        | N.EFst a => Fst (asShape (tyOf a) (el a))
        | N.ESnd a => Snd (asShape (tyOf a) (el a))
        | N.EInl (a, rTy) => orInl (trTy (tyOf a), trTy rTy) (el a)
        | N.EInr (b, lTy) => orInr (trTy lTy, trTy (tyOf b)) (el b)
        | N.ECase (sc, x1, e1, x2, e2) =>
            (case tyOf sc of
               N.TSum (l, r) =>
                 App (App (App (el sc, trTy (tyOf e)),
                   Lam (x1, trTy l, elab lvl sctx ((x1, l) :: ctx) e1)),
                   Lam (x2, trTy r, elab lvl sctx ((x2, r) :: ctx) e2))
             | _ => raise Elab "case on a non-sum")
        | N.EAbort (a, ty) => App (App (Const "ax_false_elim", trTy ty), el a)
        | N.EDNE (a, ty) => App (App (Const "ax_dneg_elim", trTy ty), el a)
        | N.ELEM ty =>
            let
              val a = trTy ty
              val na = Pi ("_", a, Const "False")
              val orT = trTy (N.TSum (ty, N.TArrow (ty, N.TBottom)))
              val inner = Lam ("_n", Pi ("_", orT, Const "False"),
                            App (Var "_n", orInr (a, na)
                              (Lam ("_a", a, App (Var "_n", orInl (a, na) (Var "_a"))))))
            in
              App (App (Const "ax_dneg_elim", orT), inner)
            end
        | N.EIffIntro (a, b) => Pair (el a, el b)
        | N.EIffElimL a => Fst (asShape (tyOf a) (el a))
        | N.EIffElimR a => Snd (asShape (tyOf a) (el a))
        | N.ETLam (x, N.ClassSort, b) => Lam (x, TClass, elab lvl ((x, N.ClassSort) :: sctx) ctx b)
        | N.ETLam (x, N.SetSort, b) =>
            Lam (x, TClass, Lam (hset x, VerifiedTheorems.IsSet (Var x), elab lvl ((x, N.SetSort) :: sctx) ctx b))
        | N.ETApp (f, t) =>
            (case tyOf f of
               N.TPi (_, N.ClassSort, _) => App (el f, trTm t)
             | N.TPi (_, N.SetSort, _) => App (App (el f, trTm t), setProof sctx ctx t)
             | _ => raise Elab "type application of a non-Pi")
        | N.EPack (w, p, N.TSigma (x, s, body)) =>
            let
              val bodyD = translateNBGTypeToDependent [(x, TClass)] body
            in
              case s of
                N.ClassSort => VerifiedTheorems.ExIntro (x, TClass, bodyD) (trTm w) (el p)
              | N.SetSort =>
                  VerifiedTheorems.ExIntro (x, TClass, VerifiedTheorems.And (VerifiedTheorems.IsSet (Var x)) bodyD)
                    (trTm w) (Pair (setProof sctx ctx w, el p))
            end
        | N.EUnpack (e1, w, h, e2) =>
            (case tyOf e1 of
               N.TSigma (x, s, body) =>
                 let
                   val bodyW = N.substTermInType x (N.FVar w) body
                   val goal = trTy (tyOf e)
                   val e2' = elab lvl ((w, s) :: sctx) ((h, bodyW) :: ctx) e2
                 in
                   case s of
                     N.ClassSort => VerifiedTheorems.ExElim (el e1) goal (w, TClass, trTy bodyW) h e2'
                   | N.SetSort =>
                       VerifiedTheorems.ExElim (el e1) goal
                         (w, TClass, VerifiedTheorems.And (VerifiedTheorems.IsSet (Var w)) (trTy bodyW)) "_hp"
                         (Let (h, trTy bodyW, Snd (Var "_hp"),
                            Let (hset w, VerifiedTheorems.IsSet (Var w), Fst (Var "_hp"), e2')))
                 end
             | _ => raise Elab "unpack of a non-existential")
        | N.ERefl t => Refl (trTm t)
        | N.ESym a =>
            (case tyOf a of
               N.TEq (t1, t2) => App (App (App (Const "ax_eq_sym", trTm t1), trTm t2), el a)
             | _ => raise Elab "sym of a non-equality")
        | N.ETrans (a, b) =>
            (case (tyOf a, tyOf b) of
               (N.TEq (t1, t2), N.TEq (_, t3)) =>
                 App (App (App (App (App (Const "ax_eq_trans", trTm t1), trTm t2), trTm t3), el a), el b)
             | _ => raise Elab "trans of non-equalities")
        | N.ERewrite (eq, x, templ, base) =>
            (case tyOf eq of
               N.TEq (t1, t2) =>
                 App (App (App (App (App (Const "ax_eq_subst",
                   Lam (x, TClass, translateNBGTypeToDependent [(x, TClass)] templ)), trTm t1), trTm t2), el eq), el base)
             | _ => raise Elab "rewrite without an equality")
        | N.EUnfold (a, _) => el a
        | N.EFold (a, _) => el a
        | N.EAxCompr (x, phi, z) =>
            (case tyOf e of
               N.TProd (N.TArrow (lhs, rhs), _) =>
                 Pair (Lam ("_h", trTy lhs, Let ("_r", trTy rhs, Var "_h", Var "_r")),
                       Lam ("_h", trTy rhs, Let ("_r", trTy lhs, Var "_h", Var "_r")))
             | _ => raise Elab "comprehension")
        | N.EAxHeredity (x, y) => Lam ("_h", trTy (N.TIn (x, y)), heredity x y (Var "_h"))
        | N.EAxPower a => App (Const "plan_exponent", trTm a)
        | N.EAxDunaevPairProj (a, b) =>
            Pair (App (App (Const "ax_dunaev_pr1", trTm a), trTm b), App (App (Const "ax_dunaev_pr2", trTm a), trTm b))
        | _ => raise Elab ("no elaboration rule for " ^ N.exprToString e)
      end
  end

  (* elaborate and check one bridged proof; NONE when it is checked, SOME reason otherwise *)
  (* prev: earlier theorems of the same file, (name, .nbg type, elaborated proof); a later
     proof may cite them, so it is checked under typed lets binding them. *)
  fun elaborateWith (prev: (string * NBGCompiler.Type * DependentSyntax.Term) list)
                    (name: string, lvl: NBGCompiler.TheoryLevel, prf: NBGCompiler.Expr)
                    : DependentSyntax.Term option * string option =
    let
      val nctx = List.map (fn (n, t, _) => (n, t)) prev
      val ty = NBGCompiler.typeCheckWithSortAndTheory lvl [] nctx prf
      val term0 = elab lvl [] nctx prf
      val term = List.foldl (fn ((n, t, p), acc) =>
                   DependentSyntax.Let (n, translateNBGTypeToDependent [] t, p, acc)) term0 prev
      val stmt = translateNBGTypeToDependent [] ty
    in
      (DependentTypeChecker.check crossCheckContext term stmt; (SOME term, NONE))
      handle DependentTypeChecker.TypeError m => (NONE, SOME m)
    end
    handle Elab m => (NONE, SOME ("elaboration: " ^ m))
         | e => (NONE, SOME ("exception: " ^ exnMessage e))

  fun elaborateAndCheck (p: string * NBGCompiler.TheoryLevel * NBGCompiler.Expr) : string option =
    #2 (elaborateWith [] p)

  (* a .nbg file: theorems in order, each may cite the earlier ones *)
  fun elaborateFile (progs: (string * NBGCompiler.TheoryLevel * NBGCompiler.Expr) list) : (string * string option) list =
    let
      fun go [] _ acc = List.rev acc
        | go ((n, l, p) :: rest) prev acc =
            let
              val (termOpt, err) = elaborateWith prev (n, l, p)
              val prev' =
                case termOpt of
                  SOME t => prev @ [(n, NBGCompiler.typeCheckWithSortAndTheory l [] (List.map (fn (a, b, _) => (a, b)) prev) p, t)]
                | NONE => prev
            in
              go rest prev' ((n, err) :: acc)
            end
    in
      go progs [] []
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
      (* [WHY] Use the same checkout selection as the module loader above: a
         repository-root invocation must not read examples from another checkout. *)
      val surfacePath =
        if OS.FileSys.access ("program/dependent_syntax.ML", []) then
          "variants/variant2_higher_order/verified_proofs_of.nbg"
        else
          "/botworkspace/set_theory_prover/variants/variant2_higher_order/verified_proofs_of.nbg"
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
      val surfaceLevel =
        case NBGSurfaceCompiler.compileFile surfacePath of
          NBGSurfaceCompiler.SurfaceCompileSuccess { theory, ... } => theory
        | _ => NBG_Predicative
      val surfacePrograms =
        List.map (fn (n, p) => (n, surfaceLevel, p)) (NBGSurfaceCompiler.extractVerifiedTheoremTerms surfacePath)
      val elabResults =
        List.map (fn (n, l, p) => (n, elaborateAndCheck (n, l, p))) bridgedProofPrograms @
        elaborateFile surfacePrograms
      val elabOk = List.length (List.filter (fn (_, r) => r = NONE) elabResults)
      val elabAllOk = (elabOk = List.length elabResults)
      val _ = print ((if elabAllOk then "[PASS] " else "[FAIL] ") ^ "Elaborated into DependentSyntax and checked by DependentTypeChecker: " ^
                     Int.toString elabOk ^ " / " ^ Int.toString (List.length elabResults) ^
                     " .nbg and bridged proofs (#8096 step 1).\n")
      val _ = List.app (fn (n, SOME m) => print ("       not yet: " ^ n ^ ": " ^
                                                  m ^ "\n")
                         | _ => ()) elabResults
      val _ = print "======================================================================\n"
    in
      if elabAllOk andalso allOk andalso surfaceOk andalso surfaceCrossOk andalso bridgedCrossOk andalso roundTripOk andalso (depCount >= 80) then ()
      else raise Fail "MKTD2 verification failed!"
    end

end;

val _ = HigherOrderAssistantMain.run ();
