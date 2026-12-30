(* The graphs of the stages and of the rank; each function with the laws includes them. *)
use "mktd1/library/stage_laws.ML";
use "mktd1/library/eq_subst.ML";

val eVStageGraph : Class.Expression =
  EInject (HC (CpSymbol ("VStageGraph", false, [])));

(* [WHY] An intersection of a class of graphs quantifies only over set graphs.
   No set graph realizes all ordinal stages.  Quantify over class functions
   inside the membership predicate instead (MK impredicative comprehension).
   This defines the common graph without trying to collect proper classes. *)
val def_v_stage_graph_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    PedestalDefinitions.new_class_definition {
      name = "def_von_neumann_stage_graph",
      params = [],
      extra_bound = [vV, vz],
      lhs = fn [] => eVStageGraph
             | _ => raise (excErr "def_von_neumann_stage_graph: arity mismatch"),
      rhs = fn [] => (fn [V_var, z_var] =>
        EInject (HC (CpKappa (ClassBound z_var
          (Fora (TyVariable_id (V_var, TClass))
            (Impl
              (And (EInject (HPClassFunc (EVar V_var)))
                (EInject (HP (TpSymbol ("isVStageSequence", false,
                  [EInject (HLO (VClass (EVar V_var)))])))))
              (In (EVar z_var) (EVar V_var)))))))
       | _ => raise (excErr "def_von_neumann_stage_graph: extra_bound mismatch"))
       | _ => raise (excErr "def_von_neumann_stage_graph: params mismatch")
    }
  end;

val def_rank_laws_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_set_rank_laws",
      params = [vR, vV],
      extra_bound = [vx, vy, vz],
      lhs = fn [R_op, V_op] =>
              EInject (HP (TpSymbol (
                "SetRankLaws",
                false,
                [EInject (HLO (VClass R_op)), EInject (HLO (VClass V_op))]
              )))
             | _ => raise (excErr "def_set_rank_laws: arity mismatch"),
      rhs = fn [R_op, V_op] => (fn [x, y, z] =>
        let
          fun r_of t = EInject (CHValOf (R_op, t))
          fun v_of t = EInject (CHValOf (V_op, t))
          fun succ_term t = ord_succ_of t
          val ex = EVar x
          val ey = EVar y
          val ez = EVar z
          val fm_x_set = Set ex
          val fam_succ_r_x =
            EInject (HC (CpKappa (ClassBound z (Exis (TyVariable_id (y, TClass))
                (And (In ey ex) (Eq ez (succ_term (r_of ey))))))))
          val law1_ord =
            Fora (TyVariable_id (x, TClass))
              (Impl fm_x_set (EInject (HPOrd (r_of ex))))
          val law2_sup =
            Fora (TyVariable_id (x, TClass))
              (Impl fm_x_set (Eq (r_of ex) (EInject (CHUnion fam_succ_r_x))))
          val law3_stage =
            Fora (TyVariable_id (x, TClass))
              (Impl fm_x_set (In ex (v_of (succ_term (r_of ex)))))
        in
          And law1_ord (And law2_sup law3_stage)
        end
       | _ => raise (excErr "def_set_rank_laws: extra_bound mismatch"))
       | _ => raise (excErr "def_set_rank_laws: params mismatch")
    }
  end;

val _ = EqSubst.expand_on_unfold def_rank_laws_cert;

val eSetRankGraph : Class.Expression =
  EInject (HC (CpSymbol ("SetRankGraph", false, [])));

(* [WHY] As for VStageGraph, class quantification must occur inside the
   comprehension.  The family of all global rank graphs is not a class of
   sets.  Existence and uniqueness of the rank function, hence SetRankLaws
   without a hypothesis, are the subject of mktd1/theories/set_rank.mktd1. *)
val def_rank_graph_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    PedestalDefinitions.new_class_definition {
      name = "def_set_rank_graph",
      params = [],
      extra_bound = [vR, vz],
      lhs = fn [] => eSetRankGraph
             | _ => raise (excErr "def_set_rank_graph: arity mismatch"),
      rhs = fn [] => (fn [R_var, z_var] =>
        EInject (HC (CpKappa (ClassBound z_var
          (Fora (TyVariable_id (R_var, TClass))
            (Impl
              (And (EInject (HPClassFunc (EVar R_var)))
                (EInject (HP (TpSymbol ("SetRankLaws", false,
                  [EInject (HLO (VClass (EVar R_var))),
                   EInject (HLO (VClass eVStageGraph))])))))
              (In (EVar z_var) (EVar R_var)))))))
       | _ => raise (excErr "def_set_rank_graph: extra_bound mismatch"))
       | _ => raise (excErr "def_set_rank_graph: params mismatch")
    }
  end;
