(**
  set_theory_prover/program/mktd3/library/library_inductive_types.ML
  Natural numbers, lists and trees encoded as W-types, and their comparison with the primitive types.
  The records are listed in VerifiedTheorems.allTheorems (verified_theorems.ML).
**)

structure LibraryInductiveTypes =
struct

  open LibraryDunaevPairs

  (* [WHY] #8226: the Peano laws and induction for the W-encoded natural numbers NatW
     (DependentEval.wDefinitions). zero <> succ and succ injective use no postulate: IsZeroW and
     PredW compute. Induction needs pst_funext (a node is sup(x, s) for every family s) and
     pst_proof_irrelevance (the label tt is the only element of Unit); this is the known gap
     between W-types and inductive types in intensional type theory (Dybjer 1997). *)
  local
    val unitT = Const "Unit"
    val boolT = Const "Bool"
    val emptyT = Const "Empty"
    val natT = Const "NatW"
    val arity = Const "NatArity"
    val tt = Const "Tt"
    val zero = Const "ZeroW"
    fun succ n = App (Const "SuccW", n)
    fun apps f xs = List.foldl (fn (x, acc) => App (acc, x)) f xs
    val trueT = Pi ("w_P", TProp, Pi ("_", Var "w_P", Var "w_P"))
    val falseT = Pi ("w_P", TProp, Var "w_P")
    val trueI = Lam ("w_P", TProp, Lam ("w_h", Var "w_P", Var "w_h"))
    fun kTy lab cod = Pi ("w_y", App (arity, lab), cod)
    val n = Var "n"
    val m = Var "m"
    val unitEtaTy = Pi ("u", unitT, Id (unitT, tt, Var "u"))
    val unitEta =
      Lam ("u", unitT, SumRec (Const "True", Const "False", Lam ("w_u2", unitT, Id (unitT, tt, Var "w_u2")),
        Lam ("w_p", Const "True",
          Transport (Const "True", Lam ("w_p2", Const "True", Id (unitT, tt, InL (Const "True", Const "False", Var "w_p2"))),
                     trueI, Var "w_p", apps (Const "pst_proof_irrelevance") [Const "True", trueI, Var "w_p"], Refl tt)),
        Lam ("w_q", falseT, App (Var "w_q", Id (unitT, tt, InR (Const "True", Const "False", Var "w_q")))),
        Var "u"))
    fun eta u = App (unitEta, u)
    fun funext (a, f, g, h) = apps (Const "pst_funext") [a, Lam ("w_fx", a, natT), f, g, h]
    val P = Var "P"
    fun Pof t = App (P, t)
    val sucTy = Pi ("n", natT, Pi ("_", Pof n, Pof (succ n)))
    fun node lab s = Sup (boolT, arity, lab, s)
    fun inl u = InL (unitT, unitT, u)
    fun inr u = InR (unitT, unitT, u)
    fun kOf lab = Pi ("w_y", App (arity, lab), Pof (App (Var "s", Var "w_y")))
    fun motiveFor x2 = Pi ("s", kTy x2 natT, Pi ("k", kOf x2, Pof (node x2 (Var "s"))))
    val z0 = Lam ("w_e", emptyT, apps (Const "EmptyElim") [natT, Var "w_e"])
    val zeroCase =
      Lam ("u", unitT, Lam ("s", kTy (inl (Var "u")) natT, Lam ("k", kOf (inl (Var "u")),
        let
          (* ex falso into a proposition: EmptyElim targets Type 0, and Prop is not in Type 0 *)
          val goal = Id (natT, App (z0, Var "w_e"), App (Var "s", Var "w_e"))
          val pointwise = Lam ("w_e", emptyT,
                            WRec (unitT, Lam ("w_u", unitT, unitT), Lam ("w_e2", emptyT, goal),
                                  Lam ("w_ax", unitT, Lam ("w_as", Pi ("w_ay", unitT, emptyT),
                                    Lam ("w_ak", Pi ("w_ay", unitT, goal), App (Var "w_ak", tt)))), Var "w_e"))
          val toS = Transport (Pi ("_", emptyT, natT),
                      Lam ("w_f", Pi ("_", emptyT, natT), Id (natT, zero, node (inl tt) (Var "w_f"))),
                      z0, Var "s", funext (emptyT, z0, Var "s", pointwise), Refl zero)
          val toU = Transport (unitT, Lam ("w_u3", unitT, Id (natT, zero, node (inl (Var "w_u3")) (Var "s"))),
                      tt, Var "u", eta (Var "u"), toS)
        in Transport (natT, P, zero, node (inl (Var "u")) (Var "s"), toU, Var "pz") end)))
    val succCase =
      Lam ("u", unitT, Lam ("s", kTy (inr (Var "u")) natT, Lam ("k", kOf (inr (Var "u")),
        let
          val st = App (Var "s", tt)
          val const = Lam ("w_y", unitT, st)
          val pointwise = Lam ("w_y", unitT,
                            Transport (unitT, Lam ("w_y2", unitT, Id (natT, st, App (Var "s", Var "w_y2"))),
                                       tt, Var "w_y", eta (Var "w_y"), Refl st))
          val toS = Transport (Pi ("_", unitT, natT),
                      Lam ("w_f", Pi ("_", unitT, natT), Id (natT, succ st, node (inr tt) (Var "w_f"))),
                      const, Var "s", funext (unitT, const, Var "s", pointwise), Refl (succ st))
          val toU = Transport (unitT, Lam ("w_u3", unitT, Id (natT, succ st, node (inr (Var "w_u3")) (Var "s"))),
                      tt, Var "u", eta (Var "u"), toS)
        in Transport (natT, P, succ st, node (inr (Var "u")) (Var "s"), toU, apps (Var "ps") [st, App (Var "k", tt)]) end)))
  in
    (* 300. every element of Unit is tt *)
    val thm_300_unit_eta : TheoremRecord = {
      id = 300, name = "thm_unit_eta", statement = unitEtaTy, proofProgram = unitEta
    }
    (* 301. Peano: 0 is not a successor, for NatW; IsZeroW computes, no postulate *)
    val thm_301_natw_zero_not_succ : TheoremRecord = {
      id = 301, name = "thm_natw_zero_not_succ",
      statement = Pi ("n", natT, Pi ("h", Id (natT, succ n, zero), Const "False")),
      proofProgram =
        Lam ("n", natT, Lam ("h", Id (natT, succ n, zero),
          App (Transport (natT, Lam ("w_q", natT, Pi ("_", App (Const "IsZeroW", Var "w_q"), App (Const "IsZeroW", succ n))),
                          succ n, zero, Var "h", Lam ("w_z", App (Const "IsZeroW", succ n), Var "w_z")),
               trueI)))
    }
    (* 302. Peano: the successor of NatW is injective; PredW computes, no postulate *)
    val thm_302_natw_succ_inj : TheoremRecord = {
      id = 302, name = "thm_natw_succ_inj",
      statement = Pi ("n", natT, Pi ("m", natT, Pi ("h", Id (natT, succ n, succ m), Id (natT, n, m)))),
      proofProgram =
        Lam ("n", natT, Lam ("m", natT, Lam ("h", Id (natT, succ n, succ m),
          Transport (natT, Lam ("w_q", natT, Id (natT, n, App (Const "PredW", Var "w_q"))), succ n, succ m, Var "h", Refl n))))
    }
    (* 303. induction on NatW into Prop, from wrec, pst_funext and pst_proof_irrelevance *)
    val thm_303_natw_induction : TheoremRecord = {
      id = 303, name = "thm_natw_induction",
      statement = Pi ("P", Pi ("_", natT, TProp), Pi ("pz", Pof zero, Pi ("ps", sucTy, Pi ("n", natT, Pof n)))),
      proofProgram =
        Lam ("P", Pi ("_", natT, TProp), Lam ("pz", Pof zero, Lam ("ps", sucTy, Lam ("n", natT,
          WRec (boolT, arity, P,
            Lam ("x", boolT, Lam ("s", kTy (Var "x") natT, Lam ("k", kOf (Var "x"),
              apps (SumRec (unitT, unitT, Lam ("w_x2", boolT, motiveFor (Var "w_x2")), zeroCase, succCase, Var "x"))
                   [Var "s", Var "k"]))),
            n)))))
    }
  end

  (* [WHY] #8226: Nat and NatW are isomorphic. Both round trips compute on constructors, so each
     is an induction whose step is congruence (transport). *)
  local
    val natW = Const "NatW"
    fun toW t = App (Const "NatToW", t)
    fun fromW t = App (Const "NatFromW", t)
  in
    val thm_313_nat_to_natw_round_trip : TheoremRecord = {
      id = 313, name = "thm_nat_to_natw_round_trip",
      statement = Pi ("n", TNat, Id (TNat, fromW (toW (Var "n")), Var "n")),
      proofProgram =
        Lam ("n", TNat, NatRec (Lam ("w_m", TNat, Id (TNat, fromW (toW (Var "w_m")), Var "w_m")), Refl (NatLit 0),
          Lam ("w_k", TNat, Lam ("w_ih", Id (TNat, fromW (toW (Var "w_k")), Var "w_k"),
            Transport (TNat, Lam ("w_q", TNat, Id (TNat, Succ (fromW (toW (Var "w_k"))), Succ (Var "w_q"))),
                       fromW (toW (Var "w_k")), Var "w_k", Var "w_ih", Refl (Succ (fromW (toW (Var "w_k"))))))),
          Var "n"))
    }
    val thm_314_natw_to_nat_round_trip : TheoremRecord =
      let
        val motive = Lam ("w_m", natW, Id (natW, toW (fromW (Var "w_m")), Var "w_m"))
        val step =
          Lam ("w_k", natW, Lam ("w_ih", Id (natW, toW (fromW (Var "w_k")), Var "w_k"),
            Transport (natW, Lam ("w_q", natW, Id (natW, App (Const "SuccW", toW (fromW (Var "w_k"))), App (Const "SuccW", Var "w_q"))),
                       toW (fromW (Var "w_k")), Var "w_k", Var "w_ih", Refl (App (Const "SuccW", toW (fromW (Var "w_k")))))))
      in {
        id = 314, name = "thm_natw_to_nat_round_trip",
        statement = Pi ("n", natW, Id (natW, toW (fromW (Var "n")), Var "n")),
        proofProgram =
          Lam ("n", natW, App (App (App (App (#proofProgram thm_303_natw_induction, motive), Refl (Const "ZeroW")), step), Var "n"))
      } end
  end

  (* [WHY] #8226: constructor laws of the W-encoded lists ListW (DependentEval.listDefinitions);
     IsNilW, HeadOrW and TailW compute, so no postulate is used. *)
  local
    val A = Var "A"
    val listT = App (Const "ListW", A)
    val nilA = App (Const "NilW", A)
    fun cons h t = App (App (App (Const "ConsW", A), h), t)
    val trueI = Lam ("w_P", TProp, Lam ("w_h", Var "w_P", Var "w_h"))
    fun forallA body = Pi ("A", Universe 0, body)
    fun lamA body = Lam ("A", Universe 0, body)
    val (a, b, l, k) = (Var "a", Var "b", Var "l", Var "k")
    val eqTy = Id (listT, cons a l, cons b k)
    fun binders body = Pi ("a", A, Pi ("l", listT, Pi ("b", A, Pi ("k", listT, Pi ("h", eqTy, body)))))
    fun lams body = Lam ("a", A, Lam ("l", listT, Lam ("b", A, Lam ("k", listT, Lam ("h", eqTy, body)))))
    fun along motive start = Transport (listT, Lam ("w_q", listT, motive (Var "w_q")), cons a l, cons b k, Var "h", start)
  in
    (* 304. a cons is not nil *)
    val thm_304_listw_cons_not_nil : TheoremRecord = {
      id = 304, name = "thm_listw_cons_not_nil",
      statement = forallA (Pi ("a", A, Pi ("l", listT, Pi ("h", Id (listT, cons a l, nilA), Const "False")))),
      proofProgram =
        lamA (Lam ("a", A, Lam ("l", listT, Lam ("h", Id (listT, cons a l, nilA),
          App (Transport (listT,
                 Lam ("w_q", listT, Pi ("_", App (App (Const "IsNilW", A), Var "w_q"), App (App (Const "IsNilW", A), cons a l))),
                 cons a l, nilA, Var "h", Lam ("w_z", App (App (Const "IsNilW", A), cons a l), Var "w_z")),
               trueI)))))
    }
    (* 305. equal conses have equal heads *)
    val thm_305_listw_cons_inj_head : TheoremRecord = {
      id = 305, name = "thm_listw_cons_inj_head",
      statement = forallA (binders (Id (A, a, b))),
      proofProgram = lamA (lams (along (fn q => Id (A, a, App (App (App (Const "HeadOrW", A), a), q))) (Refl a)))
    }
    (* 307. induction on ListW A into Prop, from wrec, pst_funext and pst_proof_irrelevance *)
    val thm_307_listw_induction : TheoremRecord =
      let
        val unitT = Const "Unit"
        val emptyT = Const "Empty"
        val tt = Const "Tt"
        val labT = TSum (unitT, A)
        val ar = App (Const "ListArity", A)
        fun node lab sv = Sup (labT, ar, lab, sv)
        fun kTy lab cod = Pi ("w_y", App (ar, lab), cod)
        fun apps f xs = List.foldl (fn (x, acc) => App (acc, x)) f xs
        val P = Var "P"
        fun Pof t = App (P, t)
        fun kOf lab = Pi ("w_y", App (ar, lab), Pof (App (Var "s", Var "w_y")))
        fun motiveFor x2 = Pi ("s", kTy x2 listT, Pi ("k", kOf x2, Pof (node x2 (Var "s"))))
        val trueC = Const "True"
        val falseT = Pi ("w_P", TProp, Var "w_P")
        val unitEta =   (* as thm_unit_eta *)
          Lam ("u", unitT, SumRec (trueC, Const "False", Lam ("w_u2", unitT, Id (unitT, tt, Var "w_u2")),
            Lam ("w_p", trueC,
              Transport (trueC, Lam ("w_p2", trueC, Id (unitT, tt, InL (trueC, Const "False", Var "w_p2"))),
                         trueI, Var "w_p", apps (Const "pst_proof_irrelevance") [trueC, trueI, Var "w_p"], Refl tt)),
            Lam ("w_q", falseT, App (Var "w_q", Id (unitT, tt, InR (trueC, Const "False", Var "w_q")))),
            Var "u"))
        fun funext (dom, f, g, h) = apps (Const "pst_funext") [dom, Lam ("w_fx", dom, listT), f, g, h]
        val z0 = Lam ("w_e", emptyT, apps (Const "EmptyElim") [listT, Var "w_e"])
        val nilCase =
          Lam ("u", unitT, Lam ("s", kTy (InL (unitT, A, Var "u")) listT, Lam ("k", kOf (InL (unitT, A, Var "u")),
            let
              val goal = Id (listT, App (z0, Var "w_e"), App (Var "s", Var "w_e"))
              val pointwise = Lam ("w_e", emptyT,
                                WRec (unitT, Lam ("w_u", unitT, unitT), Lam ("w_e2", emptyT, goal),
                                      Lam ("w_ax", unitT, Lam ("w_as", Pi ("w_ay", unitT, emptyT),
                                        Lam ("w_ak", Pi ("w_ay", unitT, goal), App (Var "w_ak", tt)))), Var "w_e"))
              val toS = Transport (Pi ("_", emptyT, listT),
                          Lam ("w_f", Pi ("_", emptyT, listT), Id (listT, nilA, node (InL (unitT, A, tt)) (Var "w_f"))),
                          z0, Var "s", funext (emptyT, z0, Var "s", pointwise), Refl nilA)
              val toU = Transport (unitT, Lam ("w_u3", unitT, Id (listT, nilA, node (InL (unitT, A, Var "w_u3")) (Var "s"))),
                          tt, Var "u", App (unitEta, Var "u"), toS)
            in Transport (listT, P, nilA, node (InL (unitT, A, Var "u")) (Var "s"), toU, Var "pn") end)))
        val consCase =
          Lam ("h", A, Lam ("s", kTy (InR (unitT, A, Var "h")) listT, Lam ("k", kOf (InR (unitT, A, Var "h")),
            let
              val st = App (Var "s", tt)
              val const = Lam ("w_y", unitT, st)
              val pointwise = Lam ("w_y", unitT,
                                Transport (unitT, Lam ("w_y2", unitT, Id (listT, st, App (Var "s", Var "w_y2"))),
                                           tt, Var "w_y", App (unitEta, Var "w_y"), Refl st))
              val toS = Transport (Pi ("_", unitT, listT),
                          Lam ("w_f", Pi ("_", unitT, listT), Id (listT, cons (Var "h") st, node (InR (unitT, A, Var "h")) (Var "w_f"))),
                          const, Var "s", funext (unitT, const, Var "s", pointwise), Refl (cons (Var "h") st))
            in Transport (listT, P, cons (Var "h") st, node (InR (unitT, A, Var "h")) (Var "s"), toS,
                          apps (Var "pc") [Var "h", st, App (Var "k", tt)]) end)))
        val consTy = Pi ("h", A, Pi ("t", listT, Pi ("_", Pof (Var "t"), Pof (cons (Var "h") (Var "t")))))
      in {
        id = 307, name = "thm_listw_induction",
        statement = forallA (Pi ("P", Pi ("_", listT, TProp), Pi ("pn", Pof nilA, Pi ("pc", consTy, Pi ("l", listT, Pof l))))),
        proofProgram =
          lamA (Lam ("P", Pi ("_", listT, TProp), Lam ("pn", Pof nilA, Lam ("pc", consTy, Lam ("l", listT,
            WRec (labT, ar, P,
              Lam ("x", labT, Lam ("s", kTy (Var "x") listT, Lam ("k", kOf (Var "x"),
                apps (SumRec (unitT, A, Lam ("w_x2", labT, motiveFor (Var "w_x2")), nilCase, consCase, Var "x"))
                     [Var "s", Var "k"]))),
              l))))))
      } end
    (* 306. equal conses have equal tails *)
    val thm_306_listw_cons_inj_tail : TheoremRecord = {
      id = 306, name = "thm_listw_cons_inj_tail",
      statement = forallA (binders (Id (listT, l, k))),
      proofProgram = lamA (lams (along (fn q => Id (listT, l, App (App (Const "TailW", A), q))) (Refl l)))
    }
  end

  (* [WHY] #8226: constructor laws of the W-encoded binary trees TreeW
     (DependentEval.treeDefinitions); IsLeafW, LabelOrW, LeftW and RightW compute, no postulate. *)
  local
    val A = Var "A"
    val treeT = App (Const "TreeW", A)
    fun leaf a = App (App (Const "LeafW", A), a)
    fun branch l r = App (App (App (Const "BranchW", A), l), r)
    fun op1 c t = App (App (Const c, A), t)
    val trueI = Lam ("w_P", TProp, Lam ("w_h", Var "w_P", Var "w_h"))
    fun forallA body = Pi ("A", Universe 0, body)
    fun lamA body = Lam ("A", Universe 0, body)
    val (a, b, l, r, l2, r2) = (Var "a", Var "b", Var "l", Var "r", Var "l2", Var "r2")
    fun along ty x y motive start = Transport (ty, Lam ("w_q", ty, motive (Var "w_q")), x, y, Var "h", start)
    val brEq = Id (treeT, branch l r, branch l2 r2)
    fun brBinders body = Pi ("l", treeT, Pi ("r", treeT, Pi ("l2", treeT, Pi ("r2", treeT, Pi ("h", brEq, body)))))
    fun brLams body = Lam ("l", treeT, Lam ("r", treeT, Lam ("l2", treeT, Lam ("r2", treeT, Lam ("h", brEq, body)))))
  in
    (* 308. a leaf is not a branch *)
    val thm_308_treew_leaf_not_branch : TheoremRecord = {
      id = 308, name = "thm_treew_leaf_not_branch",
      statement = forallA (Pi ("a", A, Pi ("l", treeT, Pi ("r", treeT, Pi ("h", Id (treeT, branch l r, leaf a), Const "False"))))),
      proofProgram =
        lamA (Lam ("a", A, Lam ("l", treeT, Lam ("r", treeT, Lam ("h", Id (treeT, branch l r, leaf a),
          App (along treeT (branch l r) (leaf a)
                 (fn q => Pi ("_", op1 "IsLeafW" q, op1 "IsLeafW" (branch l r)))
                 (Lam ("w_z", op1 "IsLeafW" (branch l r), Var "w_z")),
               trueI))))))
    }
    (* 309. leaves with equal trees have equal labels *)
    val thm_309_treew_leaf_inj : TheoremRecord = {
      id = 309, name = "thm_treew_leaf_inj",
      statement = forallA (Pi ("a", A, Pi ("b", A, Pi ("h", Id (treeT, leaf a, leaf b), Id (A, a, b))))),
      proofProgram =
        lamA (Lam ("a", A, Lam ("b", A, Lam ("h", Id (treeT, leaf a, leaf b),
          along treeT (leaf a) (leaf b) (fn q => Id (A, a, App (App (App (Const "LabelOrW", A), a), q))) (Refl a)))))
    }
    (* 312. induction on TreeW A into Prop, from wrec, pst_funext and pst_proof_irrelevance *)
    val thm_312_treew_induction : TheoremRecord =
      let
        val unitT = Const "Unit"
        val emptyT = Const "Empty"
        val boolT = Const "Bool"
        val tt = Const "Tt"
        val labT = TSum (A, unitT)
        val ar = App (Const "TreeArity", A)
        fun node lab sv = Sup (labT, ar, lab, sv)
        fun kTy lab cod = Pi ("w_y", App (ar, lab), cod)
        fun apps f xs = List.foldl (fn (x, acc) => App (acc, x)) f xs
        val P = Var "P"
        fun Pof t = App (P, t)
        fun kOf lab = Pi ("w_y", App (ar, lab), Pof (App (Var "s", Var "w_y")))
        fun motiveFor x2 = Pi ("s", kTy x2 treeT, Pi ("k", kOf x2, Pof (node x2 (Var "s"))))
        val trueC = Const "True"
        val falseT = Pi ("w_P", TProp, Var "w_P")
        val unitEta =   (* as thm_unit_eta *)
          Lam ("u", unitT, SumRec (trueC, Const "False", Lam ("w_u2", unitT, Id (unitT, tt, Var "w_u2")),
            Lam ("w_p", trueC,
              Transport (trueC, Lam ("w_p2", trueC, Id (unitT, tt, InL (trueC, Const "False", Var "w_p2"))),
                         trueI, Var "w_p", apps (Const "pst_proof_irrelevance") [trueC, trueI, Var "w_p"], Refl tt)),
            Lam ("w_q", falseT, App (Var "w_q", Id (unitT, tt, InR (trueC, Const "False", Var "w_q")))),
            Var "u"))
        fun funext (dom, f, g, h) = apps (Const "pst_funext") [dom, Lam ("w_fx", dom, treeT), f, g, h]
        val z0 = Lam ("w_e", emptyT, apps (Const "EmptyElim") [treeT, Var "w_e"])
        val leafCase =
          Lam ("a", A, Lam ("s", kTy (InL (A, unitT, Var "a")) treeT, Lam ("k", kOf (InL (A, unitT, Var "a")),
            let
              val goal = Id (treeT, App (z0, Var "w_e"), App (Var "s", Var "w_e"))
              val pointwise = Lam ("w_e", emptyT,
                                WRec (unitT, Lam ("w_u", unitT, unitT), Lam ("w_e2", emptyT, goal),
                                      Lam ("w_ax", unitT, Lam ("w_as", Pi ("w_ay", unitT, emptyT),
                                        Lam ("w_ak", Pi ("w_ay", unitT, goal), App (Var "w_ak", tt)))), Var "w_e"))
              val toS = Transport (Pi ("_", emptyT, treeT),
                          Lam ("w_f", Pi ("_", emptyT, treeT), Id (treeT, leaf (Var "a"), node (InL (A, unitT, Var "a")) (Var "w_f"))),
                          z0, Var "s", funext (emptyT, z0, Var "s", pointwise), Refl (leaf (Var "a")))
            in Transport (treeT, P, leaf (Var "a"), node (InL (A, unitT, Var "a")) (Var "s"), toS, App (Var "pl", Var "a")) end)))
        val branchCase =
          Lam ("u", unitT, Lam ("s", kTy (InR (A, unitT, Var "u")) treeT, Lam ("k", kOf (InR (A, unitT, Var "u")),
            let
              val inlB = InL (unitT, unitT, tt)
              val inrB = InR (unitT, unitT, tt)
              val sl = App (Var "s", inlB)
              val sr = App (Var "s", inrB)
              val pick = Lam ("w_b", boolT, SumRec (unitT, unitT, Lam ("w_b2", boolT, treeT),
                                                    Lam ("w_u", unitT, sl), Lam ("w_u", unitT, sr), Var "w_b"))
              fun side inj sx = Lam ("w_v", unitT,
                Transport (unitT, Lam ("w_v2", unitT, Id (treeT, sx, App (Var "s", inj (Var "w_v2")))),
                           tt, Var "w_v", App (unitEta, Var "w_v"), Refl sx))
              val pointwise = Lam ("w_b", boolT,
                SumRec (unitT, unitT, Lam ("w_b3", boolT, Id (treeT, App (pick, Var "w_b3"), App (Var "s", Var "w_b3"))),
                        side (fn v => InL (unitT, unitT, v)) sl, side (fn v => InR (unitT, unitT, v)) sr, Var "w_b"))
              val toS = Transport (Pi ("_", boolT, treeT),
                          Lam ("w_f", Pi ("_", boolT, treeT), Id (treeT, branch sl sr, node (InR (A, unitT, tt)) (Var "w_f"))),
                          pick, Var "s", funext (boolT, pick, Var "s", pointwise), Refl (branch sl sr))
              val toU = Transport (unitT, Lam ("w_u3", unitT, Id (treeT, branch sl sr, node (InR (A, unitT, Var "w_u3")) (Var "s"))),
                          tt, Var "u", App (unitEta, Var "u"), toS)
            in Transport (treeT, P, branch sl sr, node (InR (A, unitT, Var "u")) (Var "s"), toU,
                          apps (Var "pb") [sl, sr, App (Var "k", inlB), App (Var "k", inrB)]) end)))
        val leafTy = Pi ("a", A, Pof (leaf (Var "a")))
        val branchTy = Pi ("l", treeT, Pi ("r", treeT, Pi ("_", Pof l, Pi ("_", Pof r, Pof (branch l r)))))
      in {
        id = 312, name = "thm_treew_induction",
        statement = forallA (Pi ("P", Pi ("_", treeT, TProp), Pi ("pl", leafTy, Pi ("pb", branchTy, Pi ("t", treeT, Pof (Var "t")))))),
        proofProgram =
          lamA (Lam ("P", Pi ("_", treeT, TProp), Lam ("pl", leafTy, Lam ("pb", branchTy, Lam ("t", treeT,
            WRec (labT, ar, P,
              Lam ("x", labT, Lam ("s", kTy (Var "x") treeT, Lam ("k", kOf (Var "x"),
                apps (SumRec (A, unitT, Lam ("w_x2", labT, motiveFor (Var "w_x2")), leafCase, branchCase, Var "x"))
                     [Var "s", Var "k"]))),
              Var "t"))))))
      } end
    (* 310, 311. equal branches have equal left and equal right subtrees *)
    val thm_310_treew_branch_inj_left : TheoremRecord = {
      id = 310, name = "thm_treew_branch_inj_left",
      statement = forallA (brBinders (Id (treeT, l, l2))),
      proofProgram = lamA (brLams (along treeT (branch l r) (branch l2 r2) (fn q => Id (treeT, l, op1 "LeftW" q)) (Refl l)))
    }
    val thm_311_treew_branch_inj_right : TheoremRecord = {
      id = 311, name = "thm_treew_branch_inj_right",
      statement = forallA (brBinders (Id (treeT, r, r2))),
      proofProgram = lamA (brLams (along treeT (branch l r) (branch l2 r2) (fn q => Id (treeT, r, op1 "RightW" q)) (Refl r)))
    }
  end

  (* Complete table of the theorem records (count: docs/generated/MKTD3_AXIOM_FOOTPRINT.txt) *)
  (* [WHY] #8231 (operator 2026-12-09): induction for the strict W data of MKTD2
     (DependentEval.strictWDefinitions), derived from the MKTD3 records by renaming the W
     constants and pst_funext (pst_funext_small, #8233); the proofs are the same terms over small arities. *)
  local
    (* #8233: the strict proofs use pst_funext_small; the arities are small, so it applies *)
    val smallFunext = DependentSyntax.mapTerm (fn Const "pst_funext" => SOME (Const "pst_funext_small") | _ => NONE)
    fun strictW (th : TheoremRecord) id name : TheoremRecord =
      { id = id, name = name, statement = DependentEval.strictWRename (#statement th),
        proofProgram = smallFunext (DependentEval.strictWRename (#proofProgram th)) }
  in
    val thm_330_natws_induction = strictW thm_303_natw_induction 330 "thm_natws_induction"
    val thm_331_listws_induction = strictW thm_307_listw_induction 331 "thm_listws_induction"
    val thm_332_treews_induction = strictW thm_312_treew_induction 332 "thm_treews_induction"
  end

end;
