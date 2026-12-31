(* The laws and the graphs of ordinal sum, product and power. *)
use "mktd1/library/limit_ordinals.ML";
use "mktd1/library/checked_twice.ML";

val def_ord_add_laws_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_ord_add_laws",
      params = [vP],
      extra_bound = [vA, vB, vX, vY],
      lhs = fn [P] =>
              EInject (HP (TpSymbol ("OrdAddLaws", false, [EInject (HLO (VClass P))])))
             | _ => raise (excErr "def_ord_add_laws: arity mismatch"),
      rhs = fn [P] => (fn [A, B, X, Y] =>
        let
          fun bin_op op_cls (t1, t2) =
            EInject (CHValOf (op_cls, EInject (CHOPair (t1, t2))))
          fun succ_term t =
            EInject (CHBinUnion (t, EInject (CHSingleton t)))
          val eA = EVar A
          val eB = EVar B
          val eX = EVar X
          val eY = EVar Y
          val fm_ord_A = EInject (HPOrd eA)
          val fm_ord_B = EInject (HPOrd eB)
          val fm_ord_X = EInject (HPOrd eX)
          val fm_lim_X = EInject (HP (TpSymbol ("isNonemptyLimitOrd", false, [EInject (HLO (VClass eX))])))

          val law1_base =
            Fora (TyVariable_id (A, TClass))
              (EInject (HP (TpImpl (
                fm_ord_A,
                EInject (HPEq (bin_op P (eA, eEmptySet), eA))
              ))))

          val law2_succ =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpConj [fm_ord_A, fm_ord_B])),
                  EInject (HPEq (
                    bin_op P (eA, succ_term eB),
                    succ_term (bin_op P (eA, eB))
                  ))
                )))))

          val sup_add_A_X =
            EInject (CHUnion (
              EInject (HC (CpKappa (ClassBound Y (Exis (TyVariable_id (B, TClass))
                  (EInject (HP (TpConj [
                    EInject (HP (TpIn (eB, eX))),
                    EInject (HPEq (eY, bin_op P (eA, eB)))
                  ])))))))
            ))

          val law3_limit =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (X, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpConj [fm_ord_A, fm_lim_X])),
                  EInject (HPEq (bin_op P (eA, eX), sup_add_A_X))
                )))))

          val fm_ord_ABX =
            EInject (HP (TpConj [fm_ord_A, EInject (HP (TpConj [fm_ord_B, fm_ord_X]))]))

          val law4_cancel =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (Fora (TyVariable_id (X, TClass))
                  (EInject (HP (TpImpl (
                    fm_ord_ABX,
                    EInject (HP (TpImpl (
                      EInject (HPEq (bin_op P (eA, eB), bin_op P (eA, eX))),
                      EInject (HPEq (eB, eX))
                    )))
                  ))))))

          val law5_mono =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (Fora (TyVariable_id (X, TClass))
                  (EInject (HP (TpImpl (
                    fm_ord_ABX,
                    EInject (HP (TpIff (
                      EInject (HP (TpIn (eB, eX))),
                      EInject (HP (TpIn (bin_op P (eA, eB), bin_op P (eA, eX))))
                    )))
                  ))))))
        in
          EInject (HP (TpConj [
            law1_base,
            EInject (HP (TpConj [
              law2_succ,
              EInject (HP (TpConj [
                law3_limit,
                EInject (HP (TpConj [law4_cancel, law5_mono]))
              ]))
            ]))
          ]))
        end
       | _ => raise (excErr "def_ord_add_laws: extra_bound mismatch"))
       | _ => raise (excErr "def_ord_add_laws: params mismatch")
    }
  end;

val def_ord_mul_laws_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_ord_mul_laws",
      params = [vM, vP],
      extra_bound = [vA, vB, vX, vY],
      lhs = fn [M, P] =>
              EInject (HP (TpSymbol (
                "OrdMulLaws",
                false,
                [EInject (HLO (VClass M)), EInject (HLO (VClass P))]
              )))
             | _ => raise (excErr "def_ord_mul_laws: arity mismatch"),
      rhs = fn [M, P] => (fn [A, B, X, Y] =>
        let
          fun bin_op op_cls (t1, t2) =
            EInject (CHValOf (op_cls, EInject (CHOPair (t1, t2))))
          fun succ_term t =
            EInject (CHBinUnion (t, EInject (CHSingleton t)))
          val eA = EVar A
          val eB = EVar B
          val eX = EVar X
          val eY = EVar Y
          val fm_ord_A = EInject (HPOrd eA)
          val fm_ord_B = EInject (HPOrd eB)
          val fm_ord_X = EInject (HPOrd eX)
          val fm_lim_X = EInject (HP (TpSymbol ("isNonemptyLimitOrd", false, [EInject (HLO (VClass eX))])))

          val law1_base =
            Fora (TyVariable_id (A, TClass))
              (EInject (HP (TpImpl (
                fm_ord_A,
                EInject (HPEq (bin_op M (eA, eEmptySet), eEmptySet))
              ))))

          val law2_succ =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpConj [fm_ord_A, fm_ord_B])),
                  EInject (HPEq (
                    bin_op M (eA, succ_term eB),
                    bin_op P (bin_op M (eA, eB), eA)
                  ))
                )))))

          val sup_mul_A_X =
            EInject (CHUnion (
              EInject (HC (CpKappa (ClassBound Y (Exis (TyVariable_id (B, TClass))
                  (EInject (HP (TpConj [
                    EInject (HP (TpIn (eB, eX))),
                    EInject (HPEq (eY, bin_op M (eA, eB)))
                  ])))))))
            ))

          val law3_limit =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (X, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpConj [fm_ord_A, fm_lim_X])),
                  EInject (HPEq (bin_op M (eA, eX), sup_mul_A_X))
                )))))

          val fm_ord_ABX =
            EInject (HP (TpConj [fm_ord_A, EInject (HP (TpConj [fm_ord_B, fm_ord_X]))]))

          val law4_distrib =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (Fora (TyVariable_id (X, TClass))
                  (EInject (HP (TpImpl (
                    fm_ord_ABX,
                    EInject (HPEq (
                      bin_op M (eA, bin_op P (eB, eX)),
                      bin_op P (bin_op M (eA, eB), bin_op M (eA, eX))
                    ))
                  ))))))
        in
          EInject (HP (TpConj [
            law1_base,
            EInject (HP (TpConj [
              law2_succ,
              EInject (HP (TpConj [law3_limit, law4_distrib]))
            ]))
          ]))
        end
       | _ => raise (excErr "def_ord_mul_laws: extra_bound mismatch"))
       | _ => raise (excErr "def_ord_mul_laws: params mismatch")
    }
  end;

val def_ord_exp_laws_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_ord_exp_laws",
      params = [vF, vM],
      extra_bound = [vA, vB, vX, vY],
      lhs = fn [F, M] =>
              EInject (HP (TpSymbol (
                "OrdExpLaws",
                false,
                [EInject (HLO (VClass F)), EInject (HLO (VClass M))]
              )))
             | _ => raise (excErr "def_ord_exp_laws: arity mismatch"),
      rhs = fn [F, M] => (fn [A, B, X, Y] =>
        let
          fun bin_op op_cls (t1, t2) =
            EInject (CHValOf (op_cls, EInject (CHOPair (t1, t2))))
          fun succ_term t =
            EInject (CHBinUnion (t, EInject (CHSingleton t)))
          val eA = EVar A
          val eB = EVar B
          val eX = EVar X
          val eY = EVar Y
          val fm_ord_A = EInject (HPOrd eA)
          val fm_ord_B = EInject (HPOrd eB)
          val fm_lim_X = EInject (HP (TpSymbol ("isNonemptyLimitOrd", false, [EInject (HLO (VClass eX))])))
          val c1 = succ_term eEmptySet

          val law1_base =
            Fora (TyVariable_id (A, TClass))
              (EInject (HP (TpImpl (
                fm_ord_A,
                EInject (HPEq (bin_op F (eA, eEmptySet), c1))
              ))))

          val law2_succ =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpConj [fm_ord_A, fm_ord_B])),
                  EInject (HPEq (
                    bin_op F (eA, succ_term eB),
                    bin_op M (bin_op F (eA, eB), eA)
                  ))
                )))))

          val sup_exp_A_X =
            EInject (CHUnion (
              EInject (HC (CpKappa (ClassBound Y (Exis (TyVariable_id (B, TClass))
                  (EInject (HP (TpConj [
                    EInject (HP (TpIn (eB, eX))),
                    EInject (HPEq (eY, bin_op F (eA, eB)))
                  ])))))))
            ))

          val fm_pos_ord_A =
            EInject (HP (TpConj [
              fm_ord_A,
              EInject (HP (TpNeg (EInject (HPEq (eA, eEmptySet)))))
            ]))

          val law3_limit =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (X, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpConj [fm_pos_ord_A, fm_lim_X])),
                  EInject (HPEq (bin_op F (eA, eX), sup_exp_A_X))
                )))))
        in
          EInject (HP (TpConj [
            law1_base,
            EInject (HP (TpConj [law2_succ, law3_limit]))
          ]))
        end
       | _ => raise (excErr "def_ord_exp_laws: extra_bound mismatch"))
       | _ => raise (excErr "def_ord_exp_laws: params mismatch")
    }
  end;

(* 8.10 Pedestal-Checked Theorem Witnesses and Projections for def_ord_add_laws, def_ord_mul_laws, def_ord_exp_laws *)
val (
  ord_add_laws_def_thm,
  ord_mul_laws_def_thm,
  ord_exp_laws_def_thm,
  ord_add_laws_ctx_base_thm,
  ord_add_laws_ctx_succ_thm,
  ord_add_laws_ctx_limit_thm,
  ord_add_laws_ctx_left_cancel_thm,
  ord_add_laws_ctx_right_mono_thm,
  ord_mul_laws_ctx_base_thm,
  ord_mul_laws_ctx_succ_thm,
  ord_mul_laws_ctx_limit_thm,
  ord_mul_laws_ctx_left_distrib_thm,
  ord_exp_laws_ctx_base_thm,
  ord_exp_laws_ctx_succ_thm,
  ord_exp_laws_ctx_limit_thm
) =
  let
    open GlobVar
    val _ = mute ()

    val th_add_def = Thm.PedestalDef def_ord_add_laws_cert [vP, vA, vB, vX, vY]
    val th_mul_def = Thm.PedestalDef def_ord_mul_laws_cert [vM, vP, vA, vB, vX, vY]
    val th_exp_def = Thm.PedestalDef def_ord_exp_laws_cert [vF, vM, vA, vB, vX, vY]

    val loP = EInject (HLO (VClass (EVar vP)))
    val loM = EInject (HLO (VClass (EVar vM)))
    val loF = EInject (HLO (VClass (EVar vF)))

    (* Project the 5 laws from [OrdAddLaws(P)] *)
    val fm_add_P = EInject (HP (TpSymbol ("OrdAddLaws", false, [loP])))
    val th_hyp_add = Ident Fau fm_add_P
    val th_add_inst = inst loP th_add_def
    val th_add_all5 = def_to_elim (Weak (ctx_of th_hyp_add) th_add_inst) th_hyp_add
    val th_add_1 = and_elim1_I th_add_all5
    val th_add_2345 = and_elim2_I th_add_all5
    val th_add_2 = and_elim1_I th_add_2345
    val th_add_345 = and_elim2_I th_add_2345
    val th_add_3 = and_elim1_I th_add_345
    val th_add_45 = and_elim2_I th_add_345
    val th_add_4 = and_elim1_I th_add_45
    val th_add_5 = and_elim2_I th_add_45

    (* Project the 4 laws from [OrdMulLaws(M, P)] *)
    val fm_mul_MP = EInject (HP (TpSymbol ("OrdMulLaws", false, [loM, loP])))
    val th_hyp_mul = Ident Fau fm_mul_MP
    val th_mul_inst = inst loP (inst loM th_mul_def)
    val th_mul_all4 = def_to_elim (Weak (ctx_of th_hyp_mul) th_mul_inst) th_hyp_mul
    val th_mul_1 = and_elim1_I th_mul_all4
    val th_mul_234 = and_elim2_I th_mul_all4
    val th_mul_2 = and_elim1_I th_mul_234
    val th_mul_34 = and_elim2_I th_mul_234
    val th_mul_3 = and_elim1_I th_mul_34
    val th_mul_4 = and_elim2_I th_mul_34

    (* Project the 3 laws from [OrdExpLaws(F, M)] *)
    val fm_exp_FM = EInject (HP (TpSymbol ("OrdExpLaws", false, [loF, loM])))
    val th_hyp_exp = Ident Fau fm_exp_FM
    val th_exp_inst = inst loM (inst loF th_exp_def)
    val th_exp_all3 = def_to_elim (Weak (ctx_of th_hyp_exp) th_exp_inst) th_hyp_exp
    val th_exp_1 = and_elim1_I th_exp_all3
    val th_exp_23 = and_elim2_I th_exp_all3
    val th_exp_2 = and_elim1_I th_exp_23
    val th_exp_3 = and_elim2_I th_exp_23

    val verify_thm = verified_twice "Ordinal arithmetic law theorem verification failed"

    val _ = List.app verify_thm [
      th_add_def,
      th_mul_def,
      th_exp_def,
      th_add_1,
      th_add_2,
      th_add_3,
      th_add_4,
      th_add_5,
      th_mul_1,
      th_mul_2,
      th_mul_3,
      th_mul_4,
      th_exp_1,
      th_exp_2,
      th_exp_3
    ]
    val _ = unmute ()
  in
    (fn () => th_add_def,
     fn () => th_mul_def,
     fn () => th_exp_def,
     fn () => th_add_1,
     fn () => th_add_2,
     fn () => th_add_3,
     fn () => th_add_4,
     fn () => th_add_5,
     fn () => th_mul_1,
     fn () => th_mul_2,
     fn () => th_mul_3,
     fn () => th_mul_4,
     fn () => th_exp_1,
     fn () => th_exp_2,
     fn () => th_exp_3)
  end;

(* 8.11 Transfinite Recursion Operator Graphs (def_ord_add_graph, def_ord_mul_graph, def_ord_exp_graph)
   [P3 #8006, #8016]:
   The intersections of the set graphs with the laws. [WHY] They are not the graphs of the operations: the laws speak
   about every ordinal class, also ON, where a class has the value V, so no class satisfies them and each
   intersection is V. The operations are OrdSum, OrdProd and OrdPow (ordinal_operations.ML). *)

val eOrdAddGraph : Class.Expression =
  EInject (HC (CpSymbol ("OrdAddGraph", false, [])));

val eOrdMulGraph : Class.Expression =
  EInject (HC (CpSymbol ("OrdMulGraph", false, [])));

val eOrdExpGraph : Class.Expression =
  EInject (HC (CpSymbol ("OrdExpGraph", false, [])));

(* def_ord_add_graph:
   OrdAddGraph = Inter({P | OrdAddLaws(P)}) *)
val def_ord_add_graph_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_ord_add_graph",
      params = [],
      extra_bound = [vP],
      lhs = fn [] => eOrdAddGraph
             | _ => raise (excErr "def_ord_add_graph: arity mismatch"),
      rhs = fn [] => (fn [P] =>
        EInject (CHInter (
          EInject (HC (CpKappa (ClassBound P (EInject (HP (TpSymbol ("OrdAddLaws", false, [EInject (HLO (VClass (EVar P)))])))))))
        ))
       | _ => raise (excErr "def_ord_add_graph: extra_bound mismatch"))
       | _ => raise (excErr "def_ord_add_graph: params mismatch")
    }
  end;

(* def_ord_mul_graph:
   OrdMulGraph = Inter({M | OrdMulLaws(M, OrdAddGraph)}) *)
val def_ord_mul_graph_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_ord_mul_graph",
      params = [],
      extra_bound = [vM],
      lhs = fn [] => eOrdMulGraph
             | _ => raise (excErr "def_ord_mul_graph: arity mismatch"),
      rhs = fn [] => (fn [M] =>
        EInject (CHInter (
          EInject (HC (CpKappa (ClassBound M (EInject (HP (TpSymbol (
              "OrdMulLaws",
              false,
              [EInject (HLO (VClass (EVar M))), EInject (HLO (VClass eOrdAddGraph))]
            )))))))
        ))
       | _ => raise (excErr "def_ord_mul_graph: extra_bound mismatch"))
       | _ => raise (excErr "def_ord_mul_graph: params mismatch")
    }
  end;

(* def_ord_exp_graph:
   OrdExpGraph = Inter({F | OrdExpLaws(F, OrdMulGraph)}) *)
val def_ord_exp_graph_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_class_definition {
      name = "def_ord_exp_graph",
      params = [],
      extra_bound = [vF],
      lhs = fn [] => eOrdExpGraph
             | _ => raise (excErr "def_ord_exp_graph: arity mismatch"),
      rhs = fn [] => (fn [F] =>
        EInject (CHInter (
          EInject (HC (CpKappa (ClassBound F (EInject (HP (TpSymbol (
              "OrdExpLaws",
              false,
              [EInject (HLO (VClass (EVar F))), EInject (HLO (VClass eOrdMulGraph))]
            )))))))
        ))
       | _ => raise (excErr "def_ord_exp_graph: extra_bound mismatch"))
       | _ => raise (excErr "def_ord_exp_graph: params mismatch")
    }
  end;

(* Unconditional closed Thm witnesses for def_ord_add_graph,
   def_ord_mul_graph, def_ord_exp_graph, and their transfinite recursion law characterizations *)
val (
  ord_add_graph_def_thm,
  ord_mul_graph_def_thm,
  ord_exp_graph_def_thm,
  ord_add_graph_laws_iff_thm,
  ord_mul_graph_laws_iff_thm,
  ord_exp_graph_laws_iff_thm
) =
  let
    open GlobVar
    val _ = mute ()

    val th_add_g = Thm.PedestalDef def_ord_add_graph_cert [vP]
    val th_mul_g = Thm.PedestalDef def_ord_mul_graph_cert [vM]
    val th_exp_g = Thm.PedestalDef def_ord_exp_graph_cert [vF]

    val loAddG = EInject (HLO (VClass eOrdAddGraph))
    val loMulG = EInject (HLO (VClass eOrdMulGraph))
    val loExpG = EInject (HLO (VClass eOrdExpGraph))

    val th_add_laws_def = Thm.PedestalDef def_ord_add_laws_cert [vP, vA, vB, vX, vY]
    val th_mul_laws_def = Thm.PedestalDef def_ord_mul_laws_cert [vM, vP, vA, vB, vX, vY]
    val th_exp_laws_def = Thm.PedestalDef def_ord_exp_laws_cert [vF, vM, vA, vB, vX, vY]

    val th_add_g_iff = inst loAddG th_add_laws_def
    val th_mul_g_iff = inst loAddG (inst loMulG th_mul_laws_def)
    val th_exp_g_iff = inst loMulG (inst loExpG th_exp_laws_def)

    val verify_closed_thm = verified_twice "Transfinite recursion operator graph theorem verification failed"

    val _ = List.app verify_closed_thm [
      th_add_g,
      th_mul_g,
      th_exp_g,
      th_add_g_iff,
      th_mul_g_iff,
      th_exp_g_iff
    ]
    val _ = unmute ()
  in
    (fn () => th_add_g,
     fn () => th_mul_g,
     fn () => th_exp_g,
     fn () => th_add_g_iff,
     fn () => th_mul_g_iff,
     fn () => th_exp_g_iff)
  end;
