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
   without a hypothesis, are the subject of mktd1/library/set_rank.ML. *)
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

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_def_v_graph = Thm.PedestalDef def_v_stage_graph_cert [vV, vz]
    val th_def_r_laws = EqSubst.expanded_cached def_rank_laws_cert [vR, vV, vx, vy, vz]
    val th_def_r_graph = Thm.PedestalDef def_rank_graph_cert [vR, vz]
    (* [WHY] A witness may be a proper class.  These derived rules establish
       the useful direction of the corrected comprehension without assuming
       Set(F), without an existence axiom, and without claiming its laws. *)
    fun common_graph_sub_witness graph th_definition graph_var witness_laws =
      let
        fun qualifies t = And (EInject (HPClassFunc t)) (witness_laws t)
        val fm_body = Fora (TyVariable_id (graph_var, TClass))
          (Impl (qualifies (EVar graph_var)) (In ctz (EVar graph_var)))
        val bound = ClassBound vz fm_body
        val common = CKappa bound
        val th_transport = inst (lo_class ctz)
          (MP th_definition
            (inst (lo_class common)
              (inst (lo_class graph) (LeftInSound vX vY va))))
        val fm_qualified = qualifies ctF
        val fm_member = In ctz graph
        val context = Ctx_EQuote (XCtx_of_formulas [fm_member, fm_qualified])
        val th_member = InCtx (ctx1 fm_qualified) (Ident Fau fm_member)
        val th_qualified = Weak (ctx1 fm_member) (Ident Fau fm_qualified)
        val th_in_comprehension =
          def_to_elim (Weak context th_transport) th_member
        val th_all_witnesses = and_elim2_I
          (def_to_elim (Weak context (ComprIff bound)) th_in_comprehension)
        val th_in_witness = MP th_qualified (inst (lo_class ctF) th_all_witnesses)
        val th_pointwise = close_forall vz th_in_witness
        val th_sub = def_to_intro
          (Weak (ctx1 fm_qualified)
            (inst (lo_class ctF) (inst (lo_class graph) (Thm.SubDef vX vY vz))))
          th_pointwise
      in
        close_forall vF th_sub
      end
    val th_v_graph_sub_witness =
      common_graph_sub_witness eVStageGraph th_def_v_graph vV
        (fn f => EInject (HP (TpSymbol ("isVStageSequence", false,
          [EInject (HLO (VClass f))]))))
    val th_r_graph_sub_witness =
      common_graph_sub_witness eSetRankGraph th_def_r_graph vR
        (fn f => EInject (HP (TpSymbol ("SetRankLaws", false,
          [EInject (HLO (VClass f)), EInject (HLO (VClass eVStageGraph))]))))
in
val def_v_stage_graph_instance = th_def_v_graph;
val def_set_rank_laws_instance = th_def_r_laws;
val def_set_rank_graph_instance = th_def_r_graph;
val thm_v_stage_graph_sub_witness = th_v_graph_sub_witness;
val thm_set_rank_graph_sub_witness = th_r_graph_sub_witness;
end;
