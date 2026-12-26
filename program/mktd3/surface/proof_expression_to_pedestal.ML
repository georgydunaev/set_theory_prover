(**
  Shared NBG proof elaboration into the MKTD3 pedestal.
  Load the files of mktd3/pedestal/,
  verified_theorems.ML, proof_expressions.ML and proof_expression_reader.ML before this module.

  [WHY] CLI verification and the higher-order assistant must use the same
  elaborator. ProofExpressions inference guides translation; only a successful
  DependentTypeChecker.check accepts the resulting proof.
  This module is untrusted front-end code, not a new pedestal rule.
**)

structure ProofExpressionToPedestal =
struct
  open ProofExpressions

  (* Generated binders must not capture user class or hypothesis names. *)
  fun freshFor base terms =
    DependentEval.fresh base (List.concat (List.map DependentEval.freeVars terms))
  fun impl a b = DependentSyntax.Pi (freshFor "_" [b], a, b)
  fun conj a b = DependentSyntax.Sigma (freshFor "_" [b], a, b)
  fun disj a b =
    let
      val c = freshFor "C" [a, b]
      val v = DependentSyntax.Var c
    in DependentSyntax.Pi (c, DependentSyntax.TProp, impl (impl a v) (impl (impl b v) v)) end
  fun iff a b = conj (impl a b) (impl b a)

  (* Cross-check translator from ProofExpressions (Term / Type) to DependentSyntax.Term (#8092) *)
  val constantsContext : DependentTypeChecker.Context =
    ("Iota", DependentSyntax.Pi ("_", DependentSyntax.Pi ("_", DependentSyntax.TClass, DependentSyntax.TProp), DependentSyntax.TClass)) ::
    VerifiedTheorems.globalTheoremContext
  (* the library theorems that an elaborated proof cites *)
  val citedTheorems : DependentTypeChecker.Context =
    List.map (fn n => case VerifiedTheorems.recordNamed n of
                        SOME r => (n, #statement r)
                      | NONE => raise Fail ("proof_expression_to_pedestal: no library theorem " ^ n))
      ["thm_emptyset_is_set", "thm_dunaev_pr1_derived", "thm_dunaev_pr2_derived",
       "thm_dunaev_pair_set", "thm_dunaev_pair_swap_set", "thm_omega_ind",
       "thm_ordinal_iff_ordered_by_membership", "thm_ordinal_classes_trichotomy", "thm_ordinal_classes_induction",
       "thm_limitation_of_size", "thm_universal_class_hereditary", "thm_universal_class_tight"]

  val crossCheckContext : DependentTypeChecker.Context = citedTheorems @ constantsContext

  fun translateNBGTermToDependent (tm: ProofExpressions.Term) : DependentSyntax.Term =
    let
      open DependentSyntax
    in
      case tm of
        ProofExpressions.Const "set1" => Const "set1"
      | ProofExpressions.Const "set2" => Const "set2"
      | ProofExpressions.Const c => Var c
      | ProofExpressions.BVar i => Var ("_bv" ^ Int.toString i)
      | ProofExpressions.FVar x => Var x
      | ProofExpressions.Fn ("Restrict", [f, a]) => App (App (Const "Restrict", translateNBGTermToDependent f), translateNBGTermToDependent a)
      | ProofExpressions.Fn ("SubstVar", [t, x, v]) => App (App (App (Const "SubstVar", translateNBGTermToDependent t), translateNBGTermToDependent x), translateNBGTermToDependent v)
      (* [WHY] #8096: a function symbol applied to arguments is that application. Before
         2026-11-26 the symbol was dropped and the arguments folded into Dunaev pairs, so
         F(a) (ValOf) and every other function symbol translated to the same pair term. *)
      | ProofExpressions.Fn (f, args) =>
          let
            val head =
              if List.exists (fn (n, _) => n = f) crossCheckContext then Const f else Var f
          in
            List.foldl (fn (arg, acc) => App (acc, translateNBGTermToDependent arg)) head args
          end
      | ProofExpressions.CKappa (x, body) =>
          App (Const "Kappa", Lam (x, TClass, translateNBGTypeToDependent ((x, TClass) :: []) body))
      | ProofExpressions.CEps (x, body) =>
          (* eps x. phi is the global choice of MKTD3 on the class {x | phi} *)
          App (Const "choice", App (Const "Kappa", Lam (x, TClass, translateNBGTypeToDependent ((x, TClass) :: []) body)))
      | ProofExpressions.CIota (x, body) =>
          App (Const "Iota", Lam (x, TClass, translateNBGTypeToDependent ((x, TClass) :: []) body))
      | ProofExpressions.CEmpty => Const "EmptySet"
      | ProofExpressions.CUniv => Const "V"
      | ProofExpressions.CSingleton a => App (Const "Singleton", translateNBGTermToDependent a)
      | ProofExpressions.CUPair (a, b) => App (App (Const "UPair", translateNBGTermToDependent a), translateNBGTermToDependent b)
      (* [WHY] COPair is the Kuratowski pair <a, b>_K (proof_expressions.ML); translate it to its
         definition {{a},{a,b}}, not to an opaque constant. *)
      | ProofExpressions.COPair (a, b) =>
          translateNBGTermToDependent (ProofExpressions.CUPair (ProofExpressions.CSingleton a, ProofExpressions.CUPair (a, b)))
      | ProofExpressions.CDOPair (a, b) => App (App (Const "DOPair", translateNBGTermToDependent a), translateNBGTermToDependent b)
      | ProofExpressions.CPr1 p => App (Const "DunaevPr1", translateNBGTermToDependent p)
      | ProofExpressions.CPr2 p => App (Const "DunaevPr2", translateNBGTermToDependent p)
      | ProofExpressions.CBinUnion (a, b) => App (App (Const "BinUnion", translateNBGTermToDependent a), translateNBGTermToDependent b)
      | ProofExpressions.CBinInter (a, b) => App (App (Const "BinInter", translateNBGTermToDependent a), translateNBGTermToDependent b)
      | ProofExpressions.CDiff (a, b) => App (App (Const "Difference", translateNBGTermToDependent a), translateNBGTermToDependent b)
      | ProofExpressions.CUnion a => App (Const "Union", translateNBGTermToDependent a)
      | ProofExpressions.CInter a => App (Const "Inter", translateNBGTermToDependent a)
      | ProofExpressions.CPower a => App (Const "Power", translateNBGTermToDependent a)
      | ProofExpressions.CSucc a => App (Const "Succ", translateNBGTermToDependent a)
      | ProofExpressions.COmega => Const "omega"
      | ProofExpressions.COn => Const "ON"
    end

  and translateNBGTypeToDependent (extraCtx: DependentTypeChecker.Context) (ty: ProofExpressions.Type) : DependentSyntax.Term =
    let
      open DependentSyntax
      val trTm = translateNBGTermToDependent
      val trTy = translateNBGTypeToDependent extraCtx
      fun pred1 name a = App (Const name, trTm a)
      fun pred2 name a b = App (App (Const name, trTm a), trTm b)
      fun pred3 name a b c = App (App (App (Const name, trTm a), trTm b), trTm c)
    in
      case ty of
        ProofExpressions.TProp => Const "True"
      | ProofExpressions.TIn (a, b) => VerifiedTheorems.In (trTm a) (trTm b)
      | ProofExpressions.TEq (a, b) => VerifiedTheorems.Eq (trTm a) (trTm b)
      | ProofExpressions.TSet a => VerifiedTheorems.IsSet (trTm a)
      | ProofExpressions.TSub (a, b) => VerifiedTheorems.Subset (trTm a) (trTm b)
      | ProofExpressions.TProper a => VerifiedTheorems.IsProper (trTm a)
      | ProofExpressions.TTrans a => VerifiedTheorems.Trans (trTm a)
      | ProofExpressions.TOrd a => VerifiedTheorems.Ord (trTm a)
      | ProofExpressions.TLimitOrd a => pred1 "isLimitOrd" a
      | ProofExpressions.TNonemptyLimitOrd a => pred1 "isNonemptyLimitOrd" a
      | ProofExpressions.TClassPreuniverse a => pred1 "isClassPreuniverse" a
      | ProofExpressions.TFamily (r,f,g,d) =>
          List.foldl (fn (a,h) => App (h,trTm a)) (Const (ProofExpressions.familyName (r,d))) (ProofExpressions.familyArgs f g d)
      | ProofExpressions.TInd a => VerifiedTheorems.Ind (trTm a)
      | ProofExpressions.THereditary a => pred1 "isHereditary" a
      | ProofExpressions.TPowerful a => pred1 "isPowerful" a
      | ProofExpressions.TPairful a => pred1 "isPairful" a
      | ProofExpressions.TTight a => pred1 "isTight" a
      | ProofExpressions.TCardLess (a, b) => pred2 "CardLess" a b
      | ProofExpressions.TCardLessEq (a, b) => pred2 "CardLessEq" a b
      | ProofExpressions.TClassUniverse a => App (Const "isClassUniverse", trTm a)
      | ProofExpressions.TUniverse a => App (Const "isUniverse", trTm a)
      | ProofExpressions.TFunc (f, a, b) => pred3 "ClassMap" f a b
      | ProofExpressions.TInjective (f, a, b) => conj (pred3 "ClassMap" f a b) (pred1 "isClassInjection" f)
      | ProofExpressions.TArrow (a, b) => impl (trTy a) (trTy b)
      | ProofExpressions.TProd (a, b) => conj (trTy a) (trTy b)
      | ProofExpressions.TOr (a, b) => disj (trTy a) (trTy b)
      | ProofExpressions.TBottom => Const "False"
      | ProofExpressions.TTop => Const "True"
      | ProofExpressions.TNeg a => impl (trTy a) (Const "False")
      | ProofExpressions.TIff (a, b) => iff (trTy a) (trTy b)
      (* [WHY] #8096: a Set-sorted quantifier ranges over sets, so it becomes a Class
         quantifier with a Set guard (before 2026-11-26 the guard was dropped, which made
         the translated statement stronger than the .mktd3 one). The existential is the one
         impredicative existential of MKTD3 (VerifiedTheorems.Exists). *)
      | ProofExpressions.TPi (x, s, body) =>
          let val bodyDep = translateNBGTypeToDependent ((x, TClass) :: extraCtx) body in
            case s of
              ProofExpressions.SetSort => Pi (x, TClass, impl (VerifiedTheorems.IsSet (Var x)) bodyDep)
            | ProofExpressions.ClassSort => Pi (x, TClass, bodyDep)
          end
      | ProofExpressions.TSigma (x, s, body) =>
          let val bodyDep = translateNBGTypeToDependent ((x, TClass) :: extraCtx) body in
            case s of
              ProofExpressions.SetSort => VerifiedTheorems.Exists x TClass (conj (VerifiedTheorems.IsSet (Var x)) bodyDep)
            | ProofExpressions.ClassSort => VerifiedTheorems.Exists x TClass bodyDep
          end
    end

  fun freeClassVarsOfTerm (tm: ProofExpressions.Term) : string list =
    case tm of
      ProofExpressions.Const c => [c]
    | ProofExpressions.BVar i => ["_bv" ^ Int.toString i]
    | ProofExpressions.FVar x => [x]
    | ProofExpressions.Fn (_, args) => List.concat (List.map freeClassVarsOfTerm args)
    | ProofExpressions.CKappa (x, body) => List.filter (fn v => v <> x) (freeClassVarsOfType body)
    | ProofExpressions.CEps (x, body) => List.filter (fn v => v <> x) (freeClassVarsOfType body)
    | ProofExpressions.CIota (x, body) => List.filter (fn v => v <> x) (freeClassVarsOfType body)
    | ProofExpressions.CEmpty => []
    | ProofExpressions.CUniv => []
    | ProofExpressions.CSingleton a => freeClassVarsOfTerm a
    | ProofExpressions.CUPair (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | ProofExpressions.COPair (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | ProofExpressions.CDOPair (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | ProofExpressions.CPr1 p => freeClassVarsOfTerm p
    | ProofExpressions.CPr2 p => freeClassVarsOfTerm p
    | ProofExpressions.CBinUnion (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | ProofExpressions.CBinInter (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | ProofExpressions.CDiff (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | ProofExpressions.CUnion a => freeClassVarsOfTerm a
    | ProofExpressions.CInter a => freeClassVarsOfTerm a
    | ProofExpressions.CPower a => freeClassVarsOfTerm a
    | ProofExpressions.CSucc a => freeClassVarsOfTerm a
    | ProofExpressions.COmega => []
    | ProofExpressions.COn => []

  and freeClassVarsOfType (ty: ProofExpressions.Type) : string list =
    case ty of
      ProofExpressions.TProp => []
    | ProofExpressions.TIn (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | ProofExpressions.TEq (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | ProofExpressions.TSet a => freeClassVarsOfTerm a
    | ProofExpressions.TSub (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | ProofExpressions.TProper a => freeClassVarsOfTerm a
    | ProofExpressions.TTrans a => freeClassVarsOfTerm a
    | ProofExpressions.TOrd a => freeClassVarsOfTerm a
    | ProofExpressions.TLimitOrd a => freeClassVarsOfTerm a
    | ProofExpressions.TNonemptyLimitOrd a => freeClassVarsOfTerm a
    | ProofExpressions.TClassPreuniverse a => freeClassVarsOfTerm a
    | ProofExpressions.TFamily (_,f,g,d) => List.concat (List.map freeClassVarsOfTerm (ProofExpressions.familyArgs f g d))
    | ProofExpressions.TInd a => freeClassVarsOfTerm a
    | ProofExpressions.THereditary a => freeClassVarsOfTerm a
    | ProofExpressions.TPowerful a => freeClassVarsOfTerm a
    | ProofExpressions.TPairful a => freeClassVarsOfTerm a
    | ProofExpressions.TTight a => freeClassVarsOfTerm a
    | ProofExpressions.TCardLess (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | ProofExpressions.TCardLessEq (a, b) => freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | ProofExpressions.TClassUniverse a => freeClassVarsOfTerm a
    | ProofExpressions.TUniverse a => freeClassVarsOfTerm a
    | ProofExpressions.TFunc (f, a, b) => freeClassVarsOfTerm f @ freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | ProofExpressions.TInjective (f, a, b) => freeClassVarsOfTerm f @ freeClassVarsOfTerm a @ freeClassVarsOfTerm b
    | ProofExpressions.TArrow (a, b) => freeClassVarsOfType a @ freeClassVarsOfType b
    | ProofExpressions.TProd (a, b) => freeClassVarsOfType a @ freeClassVarsOfType b
    | ProofExpressions.TOr (a, b) => freeClassVarsOfType a @ freeClassVarsOfType b
    | ProofExpressions.TBottom => []
    | ProofExpressions.TTop => []
    | ProofExpressions.TNeg a => freeClassVarsOfType a
    | ProofExpressions.TIff (a, b) => freeClassVarsOfType a @ freeClassVarsOfType b
    | ProofExpressions.TPi (x, _, body) => List.filter (fn v => v <> x) (freeClassVarsOfType body)
    | ProofExpressions.TSigma (x, _, body) => List.filter (fn v => v <> x) (freeClassVarsOfType body)

  fun checkNBGTypeInDependentPedestal (ty: ProofExpressions.Type) : bool =
    let
      val fvs = freeClassVarsOfType ty
      val fvCtx = List.map (fn v => (v, DependentSyntax.TClass)) fvs
      val depTerm = translateNBGTypeToDependent fvCtx ty
    in
      (DependentTypeChecker.check (fvCtx @ crossCheckContext) depTerm DependentSyntax.TProp; true)
      handle _ => false
    end

  (* =========================================================================
     #8096 step 1: elaborate ProofExpressions proof terms (Expr) into DependentSyntax terms
     checked by DependentTypeChecker, the one MKTD3 pedestal. A Set-sorted binder becomes a
     Class binder plus a hypothesis hset_x : Set x; every place where ProofExpressions accepts a
     term as a set without proof (isKnownSetTerm) needs an explicit proof here (setProof).
     ========================================================================= *)
  exception Elab of string

  (* [WHY] #8508: a postulate of ProofExpressions.initialNBGContext is no constant of the MKTD3
     pedestal. Each one stands for its library proof here; the check below makes sure, when this
     file is loaded, that the proof has the statement of the postulate. pst_union and pst_power bind x as a set and repeat the hypothesis Set x. *)
  val infinityProof = DependentSyntax.Pair (DependentSyntax.Const "axm_omega_set", DependentSyntax.Const "thm_omega_ind")
  val postulateProofs : (string * DependentSyntax.Term) list =
    let
      open DependentSyntax
      fun setFunction axiom =
        Lam ("x", TClass, Lam ("_sx", App (Const "isSet", Var "x"),
          Lam ("hx", App (Const "isSet", Var "x"), App (App (Const axiom, Var "x"), Var "hx"))))
    in
      [("pst_dunaev_pair_set", Const "thm_dunaev_pair_set"),
       ("pst_dunaev_pair_swap_set", Const "thm_dunaev_pair_swap_set"),
       ("pst_union", setFunction "axm_union_set"),
       ("pst_power", setFunction "axm_exponent"),
       ("pst_infinity", infinityProof)]
    end
  val _ = List.app (fn (n, proof) =>
    case List.find (fn (m, _) => m = n) ProofExpressions.initialNBGContext of
      NONE => raise Fail ("proof_expression_to_pedestal: " ^ n ^ " is no postulate of initialNBGContext")
    | SOME (_, ty) =>
        DependentTypeChecker.check (citedTheorems @ constantsContext) proof
          (translateNBGTypeToDependent [] ty)
        handle DependentTypeChecker.TypeError m =>
          raise Fail ("proof_expression_to_pedestal: the proof of " ^ n ^ " does not check: " ^ m)) postulateProofs

  local
    open DependentSyntax
    structure N = ProofExpressions
    val trTm = translateNBGTermToDependent
    fun trTy ty = translateNBGTypeToDependent [] ty
    fun hset x = "hset_" ^ x
    fun lookupS (sctx, x) = case List.find (fn (k, _) => k = x) sctx of SOME (_, s) => SOME s | NONE => NONE
    fun eqT (a, b) = N.alphaEqTerm (a, b)
    fun exIntro (x, sort, body) w prf =
      let
        val c = DependentEval.fresh "C" (x :: List.concat (List.map DependentEval.freeVars [sort, body, w, prf]))
        val k = DependentEval.fresh "k" (c :: x :: List.concat (List.map DependentEval.freeVars [sort, body, w, prf]))
      in
        Lam (c, TProp, Lam (k, Pi (x, sort, impl body (Var c)), App (App (Var k, w), prf)))
      end
    (* Set x unfolds to exists Y. x in Y: heredity is an existential introduction *)
    fun heredity (x: N.Term) (y: N.Term) (p: Term) : Term =
      let val witness = freshFor "Y" [trTm x] in
        exIntro (witness, TClass, VerifiedTheorems.In (trTm x) (Var witness)) (trTm y) p
      end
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
             N.CEmpty => Const "thm_emptyset_is_set"
           | N.COmega => Const "axm_omega_set"
           | N.FVar v =>
               (case lookupS (sctx, v) of
                  SOME N.SetSort => Var (hset v)
                | _ => raise Elab ("no proof that " ^ v ^ " is a set"))
           | N.CPower a => App (App (Const "axm_exponent", trTm a), setProof sctx ctx a)
           | _ => raise Elab ("no explicit proof that " ^ N.termToString t ^ " is a set"))
    (* [WHY] DependentTypeChecker's eliminators (Fst, Snd, application) need the head shape
       syntactically; ProofExpressions reaches it by its own unfolding. Where the .mktd3 type is not
       already a product/arrow, state the unfolded type with a typed let, which the type checker
       verifies by conversion. *)
    fun asShape (ty: N.Type) (t: Term) : Term =
      case ty of
        N.TProd _ => t
      | N.TIff _ => t
      | N.TArrow _ => t
      | N.TNeg _ => t
      | N.TPi _ => t
      | _ => Let ("_u", translateNBGTypeToDependent [] (N.unfoldType ty), t, Var "_u")
    fun orIntro left (l: Term, r: Term) (prf: Term) : Term =
      let
        val used = List.concat (List.map DependentEval.freeVars [l, r, prf])
        val c = DependentEval.fresh "_Ci" used
        val f = DependentEval.fresh "_f" (c :: used)
        val g = DependentEval.fresh "_g" (f :: c :: used)
      in
        Lam (c, TProp, Lam (f, impl l (Var c), Lam (g, impl r (Var c),
          App (Var (if left then f else g), prf))))
      end
    (* [WHY] Foundation follows from the existing class-induction postulate:
       if X has no minimal member, its complement is closed under Power and
       hence contains every set. No new axiom is introduced by this proof. *)
    val foundationProof =
      let
        open VerifiedTheorems
        val x = Var "x"
        val z = Var "z"
        val bigX = Var "X"
        val bottom = Const "False"
        fun neg p = impl p bottom
        fun subset a b = Pi ("z", TClass, impl (In z a) (In z b))
        fun minimalBody y = conj (IsSet y)
          (conj (In y bigX)
            (Pi ("z", TClass, impl (IsSet z)
              (impl (conj (In z y) (In z bigX)) bottom))))
        val goal = Exists "y" TClass (minimalBody (Var "y"))
        val complement = App (Const "Kappa", Lam ("u", TClass, neg (In (Var "u") bigX)))
        fun compBody y = conj (IsSet y) (neg (In y bigX))
        val noIntersection = Lam ("z", TClass, Lam ("sz", IsSet z,
          Lam ("both", conj (In z x) (In z bigX),
            Let ("zc", compBody z,
              App (App (Var "sub", z), Fst (Var "both")),
              App (Snd (Var "zc"), Snd (Var "both"))))))
        val witness = exIntro ("y", TClass, minimalBody (Var "y")) x
          (Pair (Fst (Var "pow"), Pair (Var "inX", noIntersection)))
        val closure = Lam ("x", TClass, Lam ("hp", In x (Power complement),
          Let ("pow", conj (IsSet x) (Subset x complement), Var "hp",
            Let ("sub", subset x complement, Snd (Var "pow"),
              Pair (Fst (Var "pow"), Lam ("inX", In x bigX,
                App (Var "noMin", witness)))))))
        val nonemptyBody = conj (IsSet x) (In x bigX)
        val contradiction =
          Let ("closure", Subset (Power complement) complement, closure,
            Let ("all", subset (Const "V") complement,
              App (App (Const "axm_regularity", complement), Var "closure"),
              ExElim (Var "nonempty") bottom ("x", TClass, nonemptyBody) "member"
                (Let ("inV", In x (Const "V"), Pair (Fst (Var "member"), TrueIntro),
                  Let ("inC", compBody x, App (App (Var "all", x), Var "inV"),
                    App (Snd (Var "inC"), Snd (Var "member")))))))
      in
        Lam ("X", TClass,
          Lam ("nonempty", Exists "x" TClass nonemptyBody,
            App (App (Const "pst_dneg_elim", goal), Lam ("noMin", neg goal, contradiction))))
      end
    (* an equivalence whose sides are the same by definition *)
    fun holdsByDefinition (equivalence: N.Type) : Term =
      let
        val (l, r) = case equivalence of
            N.TIff (a, b) => (trTy a, trTy b)
          | N.TProd (N.TArrow (a, b), _) => (trTy a, trTy b)
          | _ => raise Elab ("no equivalence: " ^ N.typeToString equivalence)
        val h = freshFor "_h" [l, r]
        fun direction (from, to) = Lam (h, from, Let ("_same", to, Var h, Var "_same"))
      in
        Pair (direction (l, r), direction (r, l))
      end
    val orInl = orIntro true
    val orInr = orIntro false
  in
    fun elab (lvl: N.TheoryLevel) (sctx: N.SortContext) (ctx: N.Context) (e: N.Expr) : Term =
      let
        val tyOf = N.typeCheckWithSortAndTheory lvl sctx (ctx @ N.initialNBGContext)
        val el = elab lvl sctx ctx
      in
        case e of
          N.EVar h =>
            (* a postulate of initialNBGContext is cited as a variable of the surface context *)
            (case (List.find (fn (n, _) => n = h) ctx, List.find (fn (n, _) => n = h) postulateProofs) of
               (NONE, SOME (_, proof)) => proof
             | _ => Var h)
        | N.EAxiom ("axm_extensionality", _) =>
            (* NBG extensionality needs agreement only on sets; it follows from the MKTD3 axiom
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
                App (App (App (Const "axm_extensionality", Var "X"), Var "Y"), agreeAll))))
            end
        | N.EAxiom ("pst_foundation", _) => foundationProof
        | N.EAxiom (n, _) =>
            (case List.find (fn (name, _) => name = n) (VerifiedTheorems.derivedEqualityProofs @ postulateProofs) of
               SOME (_, proof) => proof
             | NONE =>
                 if List.exists (fn (name, _) => name = n) crossCheckContext
                 (* stated as the proof expression states it: its shape decides the next rule *)
                 then Let ("_cited", trTy (tyOf e), Const n, Var "_cited")
                 else raise Elab ("the postulate " ^ n ^ " is no axiom or theorem of the MKTD3 library"))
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
               N.TOr (l, r) =>
                 App (App (App (el sc, trTy (tyOf e)),
                   Lam (x1, trTy l, elab lvl sctx ((x1, l) :: ctx) e1)),
                   Lam (x2, trTy r, elab lvl sctx ((x2, r) :: ctx) e2))
             | _ => raise Elab "case on a non-sum")
        | N.EAbort (a, ty) => App (App (Const "false_elim", trTy ty), el a)
        | N.EDNE (a, ty) => App (App (Const "pst_dneg_elim", trTy ty), el a)
        | N.ELEM ty =>
            let
              val a = trTy ty
              val na = impl a (Const "False")
              val orT = trTy (N.TOr (ty, N.TArrow (ty, N.TBottom)))
              val n = freshFor "_n" [a, orT]
              val h = DependentEval.fresh "_a" (n :: DependentEval.freeVars a @ DependentEval.freeVars orT)
              val inner = Lam (n, impl orT (Const "False"),
                            App (Var n, orInr (a, na)
                              (Lam (h, a, App (Var n, orInl (a, na) (Var h))))))
            in
              App (App (Const "pst_dneg_elim", orT), inner)
            end
        (* [WHY] No catch-all clause: the compiler then names a proof expression without a rule. *)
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
                N.ClassSort => exIntro (x, TClass, bodyD) (trTm w) (el p)
              | N.SetSort =>
                  exIntro (x, TClass, conj (VerifiedTheorems.IsSet (Var x)) bodyD)
                    (trTm w) (Pair (setProof sctx ctx w, el p))
            end
        | N.EPack _ => raise Elab "a pack whose type is no existential"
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
                         (w, TClass, conj (VerifiedTheorems.IsSet (Var w)) (trTy bodyW)) "_hp"
                         (Let (h, trTy bodyW, Snd (Var "_hp"),
                            Let (hset w, VerifiedTheorems.IsSet (Var w), Fst (Var "_hp"), e2')))
                 end
             | _ => raise Elab "unpack of a non-existential")
        | N.ERefl t => Refl (trTm t)
        | N.ESym a =>
            (case tyOf a of
               N.TEq (t1, t2) => App (App (App (VerifiedTheorems.equalityProof "pst_eq_sym", trTm t1), trTm t2), el a)
             | _ => raise Elab "sym of a non-equality")
        | N.ETrans (a, b) =>
            (case (tyOf a, tyOf b) of
               (N.TEq (t1, t2), N.TEq (_, t3)) =>
                 App (App (App (App (App (VerifiedTheorems.equalityProof "pst_eq_trans", trTm t1), trTm t2), trTm t3), el a), el b)
             | _ => raise Elab "trans of non-equalities")
        | N.ERewrite (eq, x, templ, base) =>
            (case tyOf eq of
               N.TEq (t1, t2) =>
                 App (App (App (App (App (VerifiedTheorems.equalityProof "pst_eq_subst",
                   Lam (x, TClass, translateNBGTypeToDependent [(x, TClass)] templ)), trTm t1), trTm t2), el eq), el base)
             | _ => raise Elab "rewrite without an equality")
        (* Preserve the target type so projections and applications can see its head. *)
        | N.EUnfold (a, target) => Let ("_unfold", trTy target, el a, Var "_unfold")
        | N.EFold (a, target) => Let ("_fold", trTy target, el a, Var "_fold")
        | N.EAxCompr _ => holdsByDefinition (tyOf e)
        | N.EAxSetDef _ => holdsByDefinition (tyOf e)
        | N.EAxHeredity (x, y) =>
            let val h = freshFor "_h" [trTm x, trTm y] in
              Lam (h, trTy (N.TIn (x, y)), heredity x y (Var h))
            end
        | N.EAxExt (a, b) =>
            (* [WHY] The specialized front-end constructor is an instance of
               the same extensionality proof, not an additional postulate. *)
            App (App (el (N.EAxiom ("axm_extensionality", N.axExtensionality)), trTm a), trTm b)
        | N.EAxFoundation a => App (foundationProof, trTm a)
        | N.EAxPower a => App (Const "axm_exponent", trTm a)
        | N.EAxUnion a => App (Const "axm_union_set", trTm a)
        | N.EAxInfinity => infinityProof
        | N.EAxPairing (a, b) =>
            (* z in {a, b} is Set z /\ (z = a \/ z = b) by definition *)
            let
              val z = N.freshVar "_z" (N.unionVars (N.freeVarsTerm a) (N.freeVarsTerm b))
              val isPart = N.TOr (N.TEq (N.FVar z, a), N.TEq (N.FVar z, b))
              val inPair = N.TIn (N.FVar z, N.CUPair (a, b))
              val members = Lam (z, TClass, Lam ("_sz", trTy (N.TSet (N.FVar z)),
                Pair (Lam ("_m", trTy inPair,
                        Snd (Let ("_u", trTy (N.TProd (N.TSet (N.FVar z), isPart)), Var "_m", Var "_u"))),
                      Lam ("_c", trTy isPart, Pair (Var "_sz", Var "_c")))))
            in
              Lam ("_sets", trTy (N.TProd (N.TSet a, N.TSet b)),
                Pair (App (App (App (Const "axm_pair_set", trTm a), trTm b), Var "_sets"), members))
            end
        | N.EAxLimitationOfSize a =>
            Let ("_cited", trTy (tyOf e), App (Const "thm_limitation_of_size", trTm a), Var "_cited")
        | N.EAxGlobalChoice (x, phi) =>
            (* axm_global_choice for the class {x | phi}; both statements unfold to its formulas *)
            (case tyOf e of
               N.TArrow (nonempty, chosen) =>
                 let val h = freshFor "_h" [trTy nonempty, trTy chosen] in
                   Lam (h, trTy nonempty, Let ("_chosen", trTy chosen,
                     App (App (Const "axm_global_choice", trTm (N.CKappa (x, phi))), Var h), Var "_chosen"))
                 end
             | _ => raise Elab "global choice")
        | N.EAxGlobalChoiceExt (x, phi, psi) =>
            (* {x | phi} = {x | psi} by extensionality; choice of equal classes is equal *)
            let
              val (left, right) = (trTm (N.CKappa (x, phi)), trTm (N.CKappa (x, psi)))
              val agree = trTy (N.TPi (x, N.SetSort, N.TIff (phi, psi)))
              val used = [left, right, agree]
              val (h, z, m, w) = (freshFor "_h" used, freshFor "_z" used, freshFor "_m" used, freshFor "_w" used)
              fun chosen c = App (Const "choice", c)
              fun holds formula = DependentEval.subst x (Var z) (trTy formula)
              fun carried (from, to) (source, target) side =
                Lam (m, VerifiedTheorems.In (Var z) source,
                  Let ("_both", conj (VerifiedTheorems.IsSet (Var z)) (holds from), Var m,
                    Let ("_moved", VerifiedTheorems.In (Var z) target,
                      Pair (Fst (Var "_both"),
                        App (side (App (App (Var h, Var z), Fst (Var "_both"))), Snd (Var "_both"))), Var "_moved")))
              val sameMembers = Lam (z, TClass, Pair (carried (phi, psi) (left, right) Fst, carried (psi, phi) (right, left) Snd))
              val sameClass = App (App (App (Const "axm_extensionality", left), right), sameMembers)
            in
              Lam (h, agree,
                App (App (App (App (App (VerifiedTheorems.equalityProof "pst_eq_subst",
                  Lam (w, TClass, VerifiedTheorems.Eq (chosen left) (chosen (Var w)))), left), right), sameClass),
                  Refl (chosen left)))
            end
        | N.EAxDOPairProj (a, b) =>
            Pair (App (App (Const "thm_dunaev_pr1_derived", trTm a), trTm b), App (App (Const "thm_dunaev_pr2_derived", trTm a), trTm b))
      end
  end

  (* elaborate and check one bridged proof; NONE when it is checked, SOME reason otherwise *)
  (* prev: earlier theorems of the same file, (name, .mktd3 type, elaborated proof); a later
     proof may cite them, so it is checked under typed lets binding them. *)
  fun elaborateExpectedWith (prev: (string * ProofExpressions.Type * DependentSyntax.Term) list)
                    (name: string, lvl: ProofExpressions.TheoryLevel, ty: ProofExpressions.Type, prf: ProofExpressions.Expr)
                    : DependentSyntax.Term option * string option =
    let
      (* [WHY] Earlier terms are already closed, checked proofs. Wrapping every
         earlier theorem in every later proof causes exponential rechecking even
         for unrelated declarations. Keep only referenced names, with the newest
         declaration winning just as in the surface compiler's context. *)
      val usedNames = ProofExpressions.freeExprVars prf
      val referenced = List.foldl (fn (entry as (n, _, _), acc) =>
        if List.exists (fn used => used = n) usedNames andalso
           not (List.exists (fn (seen, _, _) => seen = n) acc)
        then entry :: acc else acc) [] (List.rev prev)
      val nctx = List.map (fn (n, t, _) => (n, t)) referenced
      val term0 = elab lvl [] nctx prf
      val term = List.foldl (fn ((n, t, p), acc) =>
                   DependentSyntax.Let (n, translateNBGTypeToDependent [] t, p, acc)) term0 referenced
      val stmt = translateNBGTypeToDependent [] ty
    in
      (DependentTypeChecker.check crossCheckContext stmt DependentSyntax.TProp;
       DependentTypeChecker.check crossCheckContext term stmt; (SOME term, NONE))
      handle DependentTypeChecker.TypeError m => (NONE, SOME m)
    end
    handle Elab m => (NONE, SOME ("elaboration: " ^ m))
         | e => (NONE, SOME ("exception: " ^ exnMessage e))

  fun elaborateWith prev (name, lvl, prf) =
    let
      val nctx = List.map (fn (n, t, _) => (n, t)) (List.rev prev)
      val ty = ProofExpressions.typeCheckWithSortAndTheory lvl [] nctx prf
    in
      elaborateExpectedWith prev (name, lvl, ty, prf)
    end
    handle e => (NONE, SOME ("exception: " ^ exnMessage e))

  (* The strict check of MKTD2 (docs/reference/rules/mktd2_rules.tex) for a formula and its proof that the
     MKTD3 pedestal accepts, as for the library records (mktd2_classification.ML): "MKTD2",
     "MKTD2 schema", or "MKTD3 only: " with the first violation. *)
  fun strictVerdict (formula: ProofExpressions.Type, t: DependentSyntax.Term) : bool * string =
    let
      val (ps1, v1) = DependentTypeChecker.strictSchema crossCheckContext (translateNBGTypeToDependent [] formula)
      val (ps2, v2) = DependentTypeChecker.strictSchema crossCheckContext t
    in
      case v1 @ v2 of
        v :: _ => (false, nameMKTD3 ^ " only: " ^ v)
      | [] => (true, if null ps1 andalso null ps2 then nameMKTD2 else nameMKTD2 ^ " schema")
    end

  (* [WHY] Check the declared formula, not merely the type inferred by the
     untrusted front end. Only successful pedestal checks enter the context of
     subsequent declarations. This also preserves per-declaration theory levels. A theorem of
     MKTD2 must also pass the strict check. *)
  fun elaborateDeclarations (decls: ProofExpressionReader.CheckedTheorem list)
      : (string * string option) list =
    let
      fun go [] _ acc = List.rev acc
        | go ((th: ProofExpressionReader.CheckedTheorem) :: rest) prev acc =
            let
              val {name, theory, formula, proofTerm, ...} = th
              val (termOpt, err) = elaborateExpectedWith prev (name, theory, formula, proofTerm)
              val prev' = case termOpt of
                  SOME t => prev @ [(name, formula, t)]
                | NONE => prev
            in
              go rest prev' ((name, err) :: acc)
            end
    in
      go decls [] []
    end

  (* #8231: strictVerdict for every declaration the MKTD3 pedestal accepts. Rejected declarations are
     left out; elaborateDeclarations reports them. *)
  fun strictDeclarations (decls: ProofExpressionReader.CheckedTheorem list) : (string * string) list =
    let
      fun go [] _ acc = List.rev acc
        | go ((th: ProofExpressionReader.CheckedTheorem) :: rest) prev acc =
            let
              val {name, theory, formula, proofTerm, ...} = th
            in
              case #1 (elaborateExpectedWith prev (name, theory, formula, proofTerm)) of
                NONE => go rest prev acc
              | SOME t =>
                  go rest (prev @ [(name, formula, t)]) ((name, #2 (strictVerdict (formula, t))) :: acc)
            end
    in
      go decls [] []
    end

  fun elaborateAndCheck (p: string * ProofExpressions.TheoryLevel * ProofExpressions.Expr) : string option =
    #2 (elaborateWith [] p)

  (* a .mktd3 file: theorems in order, each may cite the earlier ones *)
  fun elaborateFile (progs: (string * ProofExpressions.TheoryLevel * ProofExpressions.Expr) list) : (string * string option) list =
    let
      fun go [] _ acc = List.rev acc
        | go ((n, l, p) :: rest) prev acc =
            let
              val (termOpt, err) = elaborateWith prev (n, l, p)
              val prev' =
                case termOpt of
                  SOME t => prev @ [(n, ProofExpressions.typeCheckWithSortAndTheory l [] (List.map (fn (a, b, _) => (a, b)) prev) p, t)]
                | NONE => prev
            in
              go rest prev' ((n, err) :: acc)
            end
    in
      go progs [] []
    end

end;
