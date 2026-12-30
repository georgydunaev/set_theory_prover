(* U = V(U n ON) for each universe U. *)
use "mktd1/library/stage_laws.ML";
use "mktd1/library/universe_ordinals.ML";
use "mktd1/library/maps_into.ML";
use "mktd1/library/power_and_union_members.ML";
use "mktd1/library/stage_and_rank_graphs.ML";

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_def_r_laws = def_set_rank_laws_instance
    val th_eq_sym = thm_eq_sym
    val th_eq_trans = thm_eq_trans
    val th_in_uunion_iff = thm_in_unary_union_iff
    val fm_U_tr = EInject (HPTrans ctU)
    val fm_x_in_U = In ctx ctU
    (* 7. Reflexivity of equality: mktd1/library/class_equality.ML *)
    val th_eq_refl = thm_eq_refl
    (* 8. Step 0 Trivial Case (U = emptyset):
          forall V U, (isVStageSequence(V) /\ (U = emptyset)) ->
            (((U n ON) = emptyset) /\ (U = V(emptyset))) *)
    val eKappa = EInject (CHBinInter (ctU, eOn))
    val eV0 = EInject (CHValOf (ctV, eEmptySet))
    val fm_v_laws_V = EInject (HP (TpSymbol ("isVStageSequence", false, [lo_class ctV])))
    val fm_U_eq_emp = Eq ctU eEmptySet
    val fm_triv_hyp = And fm_v_laws_V fm_U_eq_emp
    val c_triv = ctx1 fm_triv_hyp
    val th_triv_id = Ident Fau fm_triv_hyp
    val th_triv_vlaws = and_elim1_I th_triv_id
    val th_triv_U_emp = and_elim2_I th_triv_id
    (* (U n ON) c= emptyset *)
    val fm_x_in_kap = In ctx eKappa
    val c_xkap_triv = Ctx_EQuote (XCtx_of_formulas [fm_x_in_kap, fm_triv_hyp])
    val th_xkt_in_kap = InCtx c_triv (Ident Fau fm_x_in_kap)
    val th_xkt_in_U =
      and_elim1_I
        (def_to_elim
          (Weak c_xkap_triv
            (inst (lo_class ctx)
              (inst (lo_class eOn) (inst (lo_class ctU) thm_in_bininter_iff))))
          th_xkt_in_kap)
    val th_lis_U_emp =
      inst (lo_class eEmptySet) (inst (lo_class ctU) (LeftInSound vX vY vz))
    val th_xkt_fa_z =
      MP (Weak (ctx1 fm_x_in_kap) th_triv_U_emp) (Weak c_xkap_triv th_lis_U_emp)
    val th_xkt_in_emp = def_to_elim (inst (lo_class ctx) th_xkt_fa_z) th_xkt_in_U
    val th_triv_kap_sub_emp =
      def_to_intro
        (Weak c_triv (inst (lo_class eEmptySet) (inst (lo_class eKappa) (Thm.SubDef vX vY vx))))
        (close_forall vx th_xkt_in_emp)
    val th_triv_kap_eq_emp =
      MP th_triv_kap_sub_emp
         (Weak c_triv (inst (lo_class eKappa) thm_subclass_emptyset_to_eq_emptyset))
    (* thm_von_neumann_stage_zero: V(emptyset) = emptyset, hence emptyset = V(emptyset), hence U = V(emptyset) *)
    val th_triv_v0_eq_emp =
      MP th_triv_vlaws (Weak c_triv (inst (lo_class ctV) thm_von_neumann_stage_zero))
    val th_triv_emp_eq_v0 =
      MP th_triv_v0_eq_emp
         (Weak c_triv (inst (lo_class eEmptySet) (inst (lo_class eV0) th_eq_sym)))
    val th_triv_U_eq_v0 =
      MP (AndR th_triv_U_emp th_triv_emp_eq_v0)
         (Weak c_triv
           (inst (lo_class eV0) (inst (lo_class eEmptySet) (inst (lo_class ctU) th_eq_trans))))
    val th_step0_trivial_empty =
      close_forall_direct vV (close_forall vU (AndR th_triv_kap_eq_emp th_triv_U_eq_v0))
    (* 9. Step 2 Base Case:
          forall V U, (isVStageSequence(V) /\ (U class-universe)) -> (V(emptyset) in U) *)
    val fm_U_univ = EInject (HPClassUniverse ctU)
    val fm_s2_base_hyp = And fm_v_laws_V fm_U_univ
    val c_s2_base = ctx1 fm_s2_base_hyp
    val th_s2b_id = Ident Fau fm_s2_base_hyp
    val th_s2b_vlaws = and_elim1_I th_s2b_id
    val th_s2b_univ = and_elim2_I th_s2b_id
    val th_s2b_v0_eq_emp =
      MP th_s2b_vlaws (Weak c_s2_base (inst (lo_class ctV) thm_von_neumann_stage_zero))
    val th_s2b_emp_eq_v0 =
      MP th_s2b_v0_eq_emp
         (Weak c_s2_base (inst (lo_class eEmptySet) (inst (lo_class eV0) th_eq_sym)))
    val th_s2b_emp_in_U =
      and_elim1_I
        (MP th_s2b_univ
            (Weak c_s2_base (inst (lo_class ctU) thm_step0_universe_emptyset_in_u)))
    val th_ris_emp_v0 =
      inst (lo_class eV0) (inst (lo_class eEmptySet) (RightInSound vX vY vW))
    val th_s2b_forall_W = MP th_s2b_emp_eq_v0 (Weak c_s2_base th_ris_emp_v0)
    val th_s2b_v0_in_U =
      def_to_elim (inst (lo_class ctU) th_s2b_forall_W) th_s2b_emp_in_U
    val th_step2_v_0_in_u =
      close_forall_direct vV (close_forall vU th_s2b_v0_in_U)
    (* 11. Step 2 Family Inclusion Lemma:
           forall V U A,
             (forall B, ((B in A) -> (V(B) in U))) ->
             ({Y | exists B, ((B in A) /\ (Y = V(B)))} c= U) *)
    val eVB = EInject (CHValOf (ctV, ctB))
    val fm_B_in_A_and_Y_eq_VB = And (In ctB ctA) (Eq ctY eVB)
    val fm_ex_B_A = Exis (TyVariable_id (vB, TClass)) fm_B_in_A_and_Y_eq_VB
    val b_fam_A = (ClassBound vY fm_ex_B_A)
    val eFamA = CKappa (b_fam_A)
    val fm_ih_A = Fora (TyVariable_id (vB, TClass)) (Impl (In ctB ctA) (In eVB ctU))
    val c_ih_A = ctx1 fm_ih_A
    val fm_Y_in_famA = In ctY eFamA
    val c_Yfam_ih = Ctx_EQuote (XCtx_of_formulas [fm_Y_in_famA, fm_ih_A])
    val th_Yfi_in_fam = InCtx c_ih_A (Ident Fau fm_Y_in_famA)
    val th_Yfi_ex_B =
      and_elim2_I
        (def_to_elim (Weak c_Yfam_ih (ComprIff b_fam_A)) th_Yfi_in_fam)
    val c_BY_ih = Ctx_EQuote (XCtx_of_formulas [fm_B_in_A_and_Y_eq_VB, fm_Y_in_famA, fm_ih_A])
    val th_BY_id = InCtx c_Yfam_ih (Ident Fau fm_B_in_A_and_Y_eq_VB)
    val th_BY_B_in_A = and_elim1_I th_BY_id
    val th_BY_Y_eq_VB = and_elim2_I th_BY_id
    val th_BY_ih =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_A_and_Y_eq_VB, fm_Y_in_famA])) (Ident Fau fm_ih_A)
    val th_BY_VB_in_U = MP th_BY_B_in_A (inst (lo_class ctB) th_BY_ih)
    val th_BY_VB_eq_Y =
      MP th_BY_Y_eq_VB
         (Weak c_BY_ih (inst (lo_class eVB) (inst (lo_class ctY) th_eq_sym)))
    val th_ris_VB_Y =
      inst (lo_class ctY) (inst (lo_class eVB) (RightInSound vX vZ vW))
    val th_BY_forall_W = MP th_BY_VB_eq_Y (Weak c_BY_ih th_ris_VB_Y)
    val th_BY_Y_in_U =
      def_to_elim (inst (lo_class ctU) th_BY_forall_W) th_BY_VB_in_U
    val th_Yfi_Y_in_U =
      MP th_Yfi_ex_B
         (ImplR (ExisL (Fm_EQuote fm_B_in_A_and_Y_eq_VB) vB vB TClass th_BY_Y_in_U))
    val th_famA_sub_U =
      def_to_intro
        (Weak c_ih_A (inst (lo_class ctU) (inst (lo_class eFamA) (Thm.SubDef vX vZ vY))))
        (close_forall vY th_Yfi_Y_in_U)
    val th_step2_v_limit_fam_sub_u =
      close_forall_direct vV (close_forall_direct vU (close_forall vA th_famA_sub_U))
    (* thm_von_neumann_stage_limit at U n ON, whose stages lie in U and so are sets:
       gl |- isVStageSequence(V), gl |- isNonemptyLimitOrd(U n ON), gl |- forall B. B in (U n ON) -> V(B) in U
       ==>  gl |- V(U n ON) = U {Y | exists B. B in (U n ON) /\ Y = V(B)} *)
    fun v_limit_stage thLaws thLim thAllB =
      let
        open SeqKitBase
        val (bv, body) = dest_fora (concl thAllB)
        val (hb, _) = dest_impl body
        val g = hb :: gl_of thAllB
        val vbU = use (allE (lift g thAllB) [EVar bv]) (hyp g hb)
        val (vb, u) = dest_in (concl vbU)
        val sets = allI bv (impI (use (allE (lift g thm_in_imp_set) [vb, u]) vbU))
        val atV = use (allE thm_von_neumann_stage_limit [ctV]) thLaws
        val (_, kappa) = dest_in hb
      in use (allE atV [kappa]) (andI thLim sets) end
    (* 12. Step 2 Main Inclusion (V_{U n ON} c= U):
           forall V U,
             (isVStageSequence(V) /\
              ((U transitive) /\
               (isLimitOrd(U n ON) /\
                forall B, ((B in (U n ON)) -> (V(B) in U))))) ->
             (V(U n ON) c= U) *)
    val eVKappa = EInject (CHValOf (ctV, eKappa))
    val fm_lim_kappa =
      EInject (HP (TpSymbol ("isNonemptyLimitOrd", false, [lo_class eKappa])))
    val fm_all_B_kap_in_U =
      Fora (TyVariable_id (vB, TClass)) (Impl (In ctB eKappa) (In eVB ctU))
    val fm_B_in_kap_and_Y_eq_VB = And (In ctB eKappa) (Eq ctY eVB)
    val fm_ex_B_kap = Exis (TyVariable_id (vB, TClass)) fm_B_in_kap_and_Y_eq_VB
    val b_fam_kap = (ClassBound vY fm_ex_B_kap)
    val eFamKap = CKappa (b_fam_kap)
    val eUnionFamKap = EInject (CHUnion eFamKap)
    val fm_s2_main_hyp =
      And fm_v_laws_V (And fm_U_tr (And fm_lim_kappa fm_all_B_kap_in_U))
    val c_s2_main = ctx1 fm_s2_main_hyp
    val th_s2m_id = Ident Fau fm_s2_main_hyp
    val th_s2m_vlaws = and_elim1_I th_s2m_id
    val th_s2m_rest1 = and_elim2_I th_s2m_id
    val th_s2m_U_tr = and_elim1_I th_s2m_rest1
    val th_s2m_rest2 = and_elim2_I th_s2m_rest1
    val th_s2m_lim_kap = and_elim1_I th_s2m_rest2
    val th_s2m_all_B = and_elim2_I th_s2m_rest2
    val th_s2m_fam_sub_U =
      MP th_s2m_all_B
         (Weak c_s2_main
           (inst (lo_class eKappa)
             (inst (lo_class ctU) (inst (lo_class ctV) th_step2_v_limit_fam_sub_u))))
    val th_s2m_vkap_eq_ufam = v_limit_stage th_s2m_vlaws th_s2m_lim_kap th_s2m_all_B
    val th_lis_vkap_ufam =
      inst (lo_class eUnionFamKap) (inst (lo_class eVKappa) (LeftInSound vX vY vz))
    val th_s2m_fa_z_vkap_ufam =
      MP th_s2m_vkap_eq_ufam (Weak c_s2_main th_lis_vkap_ufam)
    val fm_w_in_vkap = In ctw eVKappa
    val c_wvkap = Ctx_EQuote (XCtx_of_formulas [fm_w_in_vkap, fm_s2_main_hyp])
    val th_wvk_in = InCtx c_s2_main (Ident Fau fm_w_in_vkap)
    val th_wvk_in_ufam =
      def_to_elim
        (inst (lo_class ctw) (Weak (ctx1 fm_w_in_vkap) th_s2m_fa_z_vkap_ufam))
        th_wvk_in
    val th_wvk_ex_y =
      and_elim2_I
        (def_to_elim
          (Weak c_wvkap (inst (lo_class ctw) (inst (lo_class eFamKap) th_in_uunion_iff)))
          th_wvk_in_ufam)
    val fm_y_in_fam_and_wy = And (In cty eFamKap) (In ctw cty)
    val c_yf_wvk = Ctx_EQuote (XCtx_of_formulas [fm_y_in_fam_and_wy, fm_w_in_vkap, fm_s2_main_hyp])
    val th_yf_id = InCtx c_wvkap (Ident Fau fm_y_in_fam_and_wy)
    val th_yf_in_fam = and_elim1_I th_yf_id
    val th_yf_w_in_y = and_elim2_I th_yf_id
    val th_yf_fam_sub_U_unf =
      def_to_elim
        (Weak c_yf_wvk (inst (lo_class ctU) (inst (lo_class eFamKap) (Thm.SubDef vX vY va))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_y_in_fam_and_wy, fm_w_in_vkap])) th_s2m_fam_sub_U)
    val th_yf_y_in_U = MP th_yf_in_fam (inst (lo_class cty) th_yf_fam_sub_U_unf)
    val th_yf_U_tr_unf =
      def_to_elim
        (Weak c_yf_wvk (inst (lo_class ctU) (Thm.TransDef vA vB)))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_y_in_fam_and_wy, fm_w_in_vkap])) th_s2m_U_tr)
    val th_yf_y_sub_U = MP th_yf_y_in_U (inst (lo_class cty) th_yf_U_tr_unf)
    val th_yf_y_sub_U_unf =
      def_to_elim
        (Weak c_yf_wvk (inst (lo_class ctU) (inst (lo_class cty) (Thm.SubDef vX vY va))))
        th_yf_y_sub_U
    val th_yf_w_in_U = MP th_yf_w_in_y (inst (lo_class ctw) th_yf_y_sub_U_unf)
    val th_wvk_w_in_U =
      MP th_wvk_ex_y
         (ImplR (ExisL (Fm_EQuote fm_y_in_fam_and_wy) vy vy TClass th_yf_w_in_U))
    val th_s2m_vkap_sub_U =
      def_to_intro
        (Weak c_s2_main (inst (lo_class ctU) (inst (lo_class eVKappa) (Thm.SubDef vX vY vw))))
        (close_forall vw th_wvk_w_in_U)
    val th_step2_v_kappa_sub_u =
      close_forall_direct vV (close_forall vU th_s2m_vkap_sub_U)
    val eRy = EInject (CHValOf (ctR, cty))
    val fm_U_pf = EInject (HPPairful ctU)
    val fm_u_union_closed =
      Fora (TyVariable_id (vx, TClass))
        (Impl (In ctx ctU) (In (EInject (CHUnion ctx)) ctU))
    val fm_ih_rank_x =
      Fora (TyVariable_id (vy, TClass))
        (Impl (In cty ctx) (Impl (In cty ctU) (In eRy ctU)))
    val fm_s3_ind_hyp =
      And (And fm_U_tr (And fm_U_pf fm_u_union_closed))
          (And fm_x_in_U fm_ih_rank_x)
    val c_s3_ind = ctx1 fm_s3_ind_hyp
    val fm_y_in_x = In cty ctx
    val c_yx_s3 = Ctx_EQuote (XCtx_of_formulas [fm_y_in_x, fm_s3_ind_hyp])
    val th_s3i_y_in_x = InCtx c_s3_ind (Ident Fau fm_y_in_x)
    val th_s3i_hyp = Weak (ctx1 fm_y_in_x) (Ident Fau fm_s3_ind_hyp)
    val th_s3i_u_props = and_elim1_I th_s3i_hyp
    val th_s3i_U_tr = and_elim1_I th_s3i_u_props
    val th_s3i_pf_uc = and_elim2_I th_s3i_u_props
    val th_s3i_x_props = and_elim2_I th_s3i_hyp
    val th_s3i_x_in_U = and_elim1_I th_s3i_x_props
    val th_s3i_ih = and_elim2_I th_s3i_x_props
    val th_s3i_U_tr_unf =
      def_to_elim (Weak c_yx_s3 (inst (lo_class ctU) (Thm.TransDef vA vB))) th_s3i_U_tr
    val th_s3i_x_sub_U = MP th_s3i_x_in_U (inst (lo_class ctx) th_s3i_U_tr_unf)
    val th_s3i_x_sub_U_unf =
      def_to_elim
        (Weak c_yx_s3 (inst (lo_class ctU) (inst (lo_class ctx) (Thm.SubDef vX vY va))))
        th_s3i_x_sub_U
    val th_s3i_y_in_U = MP th_s3i_y_in_x (inst (lo_class cty) th_s3i_x_sub_U_unf)
    val th_s3i_Ry_in_U =
      MP th_s3i_y_in_U (MP th_s3i_y_in_x (inst (lo_class cty) th_s3i_ih))
    val th_s3i_succ_Ry_in_U =
      MP (AndR th_s3i_pf_uc th_s3i_Ry_in_U)
         (Weak c_yx_s3
           (inst (lo_class eRy) (inst (lo_class ctU) thm_step1b_succ_in_u)))
    val th_s3i_fa_y = close_forall vy th_s3i_succ_Ry_in_U
    val th_step3_rank_succ_in_u =
      close_forall_direct vR (close_forall_direct vU (close_forall vx th_s3i_fa_y))
    val fm_r_laws_RV =
      EInject (HP (TpSymbol ("SetRankLaws", false, [lo_class ctR, lo_class ctV])))
    val eRx = EInject (CHValOf (ctR, ctx))
    val fm_all_x_rank_in_U =
      Fora (TyVariable_id (vx, TClass)) (Impl (In ctx ctU) (In eRx ctU))
    val fm_s3_main_hyp =
      And fm_v_laws_V
          (And fm_r_laws_RV
               (And fm_lim_kappa
                    (And fm_all_B_kap_in_U fm_all_x_rank_in_U)))
    val c_s3_main = ctx1 fm_s3_main_hyp
    val th_s3m_id = Ident Fau fm_s3_main_hyp
    val th_s3m_vlaws = and_elim1_I th_s3m_id
    val th_s3m_rest1 = and_elim2_I th_s3m_id
    val th_s3m_rlaws = and_elim1_I th_s3m_rest1
    val th_s3m_rest2 = and_elim2_I th_s3m_rest1
    val th_s3m_lim_kap = and_elim1_I th_s3m_rest2
    val th_s3m_rest3 = and_elim2_I th_s3m_rest2
    val th_s3m_all_B = and_elim1_I th_s3m_rest3
    val th_s3m_all_x = and_elim2_I th_s3m_rest3
    val th_s3m_vkap_eq_ufam = v_limit_stage th_s3m_vlaws th_s3m_lim_kap th_s3m_all_B
    val th_s3m_fa_z_vkap_ufam =
      MP th_s3m_vkap_eq_ufam (Weak c_s3_main th_lis_vkap_ufam)
    val th_s3m_rlaws_unf =
      def_to_elim
        (Weak c_s3_main (inst (lo_class ctV) (inst (lo_class ctR) th_def_r_laws)))
        th_s3m_rlaws
    val th_s3m_rlaw1 = and_elim1_I th_s3m_rlaws_unf
    val th_s3m_rlaw3 = and_elim2_I (and_elim2_I th_s3m_rlaws_unf)
    val th_s3m_lim_unf =
      def_to_elim
        (Weak c_s3_main
          (inst (lo_class eKappa) (Thm.PedestalDef def_nonempty_limit_ord_cert [vA])))
        th_s3m_lim_kap
    val th_s3m_lim_succ_closed = and_elim2_I (def_to_elim
      (Weak c_s3_main (inst (lo_class eKappa) (EqSubst.expanded_cached def_limit_ord_cert [vA,vB])))
      (and_elim1_I th_s3m_lim_unf))
    (* Work with element a in U *)
    val eRa = EInject (CHValOf (ctR, cta))
    val eSuccRa = EInject (CHBinUnion (eRa, EInject (CHSingleton eRa)))
    val eVSuccRa = EInject (CHValOf (ctV, eSuccRa))
    val fm_a_in_U = In cta ctU
    val c_aU_s3 = Ctx_EQuote (XCtx_of_formulas [fm_a_in_U, fm_s3_main_hyp])
    val th_aU_in_U = InCtx c_s3_main (Ident Fau fm_a_in_U)
    val th_aU_a_set = in_to_set cta ctU th_aU_in_U
    val th_aU_Ra_ord =
      MP th_aU_a_set
         (inst (lo_class cta) (Weak (ctx1 fm_a_in_U) th_s3m_rlaw1))
    val th_aU_a_in_VSuccRa =
      MP th_aU_a_set
         (inst (lo_class cta) (Weak (ctx1 fm_a_in_U) th_s3m_rlaw3))
    val th_aU_Ra_in_U =
      MP th_aU_in_U
         (inst (lo_class cta) (Weak (ctx1 fm_a_in_U) th_s3m_all_x))
    val th_aU_Ra_set = in_to_set eRa ctU th_aU_Ra_in_U
    val th_aU_Ra_in_On =
      MP (AndR th_aU_Ra_set th_aU_Ra_ord)
         (Weak c_aU_s3 (inst (lo_class eRa) thm_set_ord_to_in_on))
    val th_aU_Ra_in_kap =
      def_to_intro
        (Weak c_aU_s3
          (inst (lo_class eRa)
            (inst (lo_class eOn) (inst (lo_class ctU) thm_in_bininter_iff))))
        (AndR th_aU_Ra_in_U th_aU_Ra_in_On)
    val th_aU_SuccRa_in_kap =
      MP th_aU_Ra_in_kap
         (inst (lo_class eRa) (Weak (ctx1 fm_a_in_U) th_s3m_lim_succ_closed))
    val th_aU_VSuccRa_in_U =
      MP th_aU_SuccRa_in_kap
         (inst (lo_class eSuccRa) (Weak (ctx1 fm_a_in_U) th_s3m_all_B))
    val th_aU_VSuccRa_set = in_to_set eVSuccRa ctU th_aU_VSuccRa_in_U
    val th_aU_VSuccRa_eq_self =
      Weak c_aU_s3 (inst (lo_class eVSuccRa) th_eq_refl)
    val th_aU_ex_B_kap =
      ExisR
        (Fm_EQuote (And (In ctB eKappa) (Eq eVSuccRa eVB)))
        (lo_class eSuccRa)
        vB
        (AndR th_aU_SuccRa_in_kap th_aU_VSuccRa_eq_self)
    val th_fa_Y_compr_kap = close_forall_direct vY (ComprIff b_fam_kap)
    val th_aU_VSuccRa_in_fam =
      def_to_intro
        (Weak c_aU_s3 (inst (lo_class eVSuccRa) th_fa_Y_compr_kap))
        (AndR th_aU_VSuccRa_set th_aU_ex_B_kap)
    val th_aU_ex_y_fam =
      ExisR
        (Fm_EQuote (And (In cty eFamKap) (In cta cty)))
        (lo_class eVSuccRa)
        vy
        (AndR th_aU_VSuccRa_in_fam th_aU_a_in_VSuccRa)
    val th_aU_a_in_ufam =
      def_to_intro
        (Weak c_aU_s3 (inst (lo_class cta) (inst (lo_class eFamKap) th_in_uunion_iff)))
        (AndR th_aU_a_set th_aU_ex_y_fam)
    val th_aU_a_in_vkap =
      def_to_intro
        (inst (lo_class cta) (Weak (ctx1 fm_a_in_U) th_s3m_fa_z_vkap_ufam))
        th_aU_a_in_ufam
    val th_s3m_U_sub_vkap =
      def_to_intro
        (Weak c_s3_main (inst (lo_class eVKappa) (inst (lo_class ctU) (Thm.SubDef vX vY va))))
        (close_forall va th_aU_a_in_vkap)
    val th_step3_u_sub_v_kappa =
      close_forall_direct vV (close_forall_direct vR (close_forall vU th_s3m_U_sub_vkap))
    val fm_concl_hyp =
      And fm_v_laws_V
          (And fm_r_laws_RV
               (And fm_U_univ
                    (And fm_all_B_kap_in_U fm_all_x_rank_in_U)))
    val c_concl = ctx1 fm_concl_hyp
    val th_cn_id = Ident Fau fm_concl_hyp
    val th_cn_vlaws = and_elim1_I th_cn_id
    val th_cn_rest1 = and_elim2_I th_cn_id
    val th_cn_rlaws = and_elim1_I th_cn_rest1
    val th_cn_rest2 = and_elim2_I th_cn_rest1
    val th_cn_univ = and_elim1_I th_cn_rest2
    val th_cn_rest3 = and_elim2_I th_cn_rest2
    val th_cn_all_B = and_elim1_I th_cn_rest3
    val th_cn_all_x = and_elim2_I th_cn_rest3
    val th_cn_U_tr =
      MP th_cn_univ
         (Weak c_concl (inst (lo_class ctU) (forall_u_universe_transitive_thm ())))
    val th_cn_lim_kap =
      MP th_cn_univ
         (Weak c_concl (inst (lo_class ctU) thm_step1c_kappa_is_limit_ord))
    val th_cn_s2_hyp =
      AndR th_cn_vlaws (AndR th_cn_U_tr (AndR th_cn_lim_kap th_cn_all_B))
    val th_cn_vkap_sub_U =
      MP th_cn_s2_hyp
         (Weak c_concl (inst (lo_class ctU) (inst (lo_class ctV) th_step2_v_kappa_sub_u)))
    val th_cn_s3_hyp =
      AndR th_cn_vlaws
           (AndR th_cn_rlaws
                 (AndR th_cn_lim_kap (AndR th_cn_all_B th_cn_all_x)))
    val th_cn_U_sub_vkap =
      MP th_cn_s3_hyp
         (Weak c_concl
           (inst (lo_class ctU)
             (inst (lo_class ctR) (inst (lo_class ctV) th_step3_u_sub_v_kappa))))
    val th_cn_U_eq_vkap =
      def_to_intro
        (Weak c_concl (inst (lo_class eVKappa) (inst (lo_class ctU) (Thm.EqDef vA vB))))
        (AndR th_cn_U_sub_vkap th_cn_vkap_sub_U)
    val th_cn_both = AndR th_cn_lim_kap th_cn_U_eq_vkap
    val th_universe_eq_v_inter_on =
      close_forall_direct vV (close_forall_direct vR (close_forall vU th_cn_both))
    (* 16. Specialization to the canonical operators VStageGraph and SetRankGraph *)
    val th_universe_eq_canonical_v_inter_on =
      inst (lo_class eSetRankGraph)
        (inst (lo_class eVStageGraph) th_universe_eq_v_inter_on)
in
val thm_step0_trivial_empty_u = th_step0_trivial_empty;
val thm_step2_v_0_in_u = th_step2_v_0_in_u;
val thm_step2_v_limit_fam_sub_u = th_step2_v_limit_fam_sub_u;
val thm_step2_v_kappa_sub_u = th_step2_v_kappa_sub_u;
val thm_step3_rank_succ_in_u = th_step3_rank_succ_in_u;
val thm_step3_u_sub_v_kappa = th_step3_u_sub_v_kappa;
val thm_universe_eq_v_inter_on = th_universe_eq_v_inter_on;
val thm_universe_eq_canonical_v_inter_on = th_universe_eq_canonical_v_inter_on;
end;

(* [WHY] Stated with MapsInto (def_maps_into) *)
val thm_universe_eq_canonical_v_inter_on = EqSubst.fold_with fold_maps_into thm_universe_eq_canonical_v_inter_on;

val thm_step3_u_sub_v_kappa = EqSubst.fold_with fold_maps_into thm_step3_u_sub_v_kappa;
val thm_step2_v_kappa_sub_u = EqSubst.fold_with fold_maps_into thm_step2_v_kappa_sub_u;
val thm_universe_eq_canonical_v_inter_on = Thm.name_theorem "thm_universe_eq_von_neumann_stage_inter_on" thm_universe_eq_canonical_v_inter_on;  (* #8220: cited by name *)
val thm_step3_u_sub_v_kappa = Thm.name_theorem "thm_universe_sub_von_neumann_stage" thm_step3_u_sub_v_kappa;  (* #8220: cited by name *)
val thm_step2_v_kappa_sub_u = Thm.name_theorem "thm_von_neumann_stage_sub_universe" thm_step2_v_kappa_sub_u;  (* #8220: cited by name *)
