(* Two approximations agree where both are defined; the recursion equation. *)
use "mktd1/library/class_of_ordinals.ML";
use "mktd1/library/recursion_approximations.ML";

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_def_approx = def_transfinite_approx_instance
    val th_def_trec = def_transfinite_rec_graph_instance
    val th_in_restrict_iff = thm_in_restrict_iff
    val eSets = EInject (CHSets)
    val eOn = EInject (CHOn)
    val b_top_v = (ClassBound va Top)
    val kappa_top_v = CKappa (b_top_v)
    val th_univ_def_v = Thm.UnivClassDef va
    val th_lis_univ_v =
      inst (lo_class kappa_top_v)
        (inst (lo_class eSets) (LeftInSound vX vY vz))
    val th_fa_z_in_V_iff_k = MP th_univ_def_v th_lis_univ_v
    val th_a_in_V_iff_k = inst (lo_class cta) th_fa_z_in_V_iff_k
    val th_a_in_k_top_iff = ComprIff b_top_v
    val fm_a_set_v = Set cta
    val c_a_set_v = ctx1 fm_a_set_v
    val th_a_set_to_in_V =
      def_to_intro
        (Weak c_a_set_v th_a_in_V_iff_k)
        (def_to_intro
          (Weak c_a_set_v th_a_in_k_top_iff)
          (AndR (Ident Fau fm_a_set_v) (A13 c_a_set_v)))
    val th_fa_set_to_in_V = close_forall va th_a_set_to_in_V
    fun set_to_in_V (t: Class.Expression) (th_t_set: Thm) : Thm =
      MP th_t_set (Weak (ctx_of th_t_set) (inst (lo_class t) th_fa_set_to_in_V))
    val th_def_func = Thm.PedestalDef def_function_cert [vf]
    val fm_ap_Gg = fmTransfiniteApprox (ctG, ctg)
    val c_ap_Gg = ctx1 fm_ap_Gg
    val th_ap_Gg_id = Ident Fau fm_ap_Gg
    val th_ap_Gg_unf =
      def_to_elim
        (Weak c_ap_Gg (inst (lo_class ctg) (inst (lo_class ctG) th_def_approx)))
        th_ap_Gg_id
    val th_g_is_func = and_elim1_I th_ap_Gg_unf
    val th_g_func_unf =
      def_to_elim
        (Weak c_ap_Gg (inst (lo_class ctg) th_def_func))
        th_g_is_func
    val th_g_is_set_from_ap = and_elim2_I th_g_func_unf
    val b_approx_cls = (ClassBound vg (fmTransfiniteApprox (ctG, ctg)))
    val eApproxCls = CKappa (b_approx_cls)
    val th_g_in_AC_iff = ComprIff b_approx_cls
    val th_ap_to_g_in_AC =
      def_to_intro
        (Weak c_ap_Gg th_g_in_AC_iff)
        (AndR th_g_is_set_from_ap th_ap_Gg_id)
    val eTRecG = eTransfiniteRec ctG
    val eUnionApproxCls = EInject (CHUnion eApproxCls)
    val th_trec_G = inst (lo_class ctG) th_def_trec
    val th_lis_trec =
      inst (lo_class eUnionApproxCls) (inst (lo_class eTRecG) (LeftInSound vX vY vz))
    val th_z_in_trec_iff_u =
      inst (lo_class ctz) (MP th_trec_G th_lis_trec)
    val fm_z_in_g = In ctz ctg
    val c_zg_ap = Ctx_EQuote (XCtx_of_formulas [fm_z_in_g, fm_ap_Gg])
    val th_zga_in_g = InCtx c_ap_Gg (Ident Fau fm_z_in_g)
    val th_zga_in_AC = Weak (ctx1 fm_z_in_g) th_ap_to_g_in_AC
    val fm_y_in_AC_and_zy = And (In cty eApproxCls) (In ctz cty)
    val th_zga_ex_y =
      ExisR (Fm_EQuote fm_y_in_AC_and_zy) (lo_class ctg) vy (AndR th_zga_in_AC th_zga_in_g)
    val th_zga_z_set = in_to_set ctz ctg th_zga_in_g
    val th_zga_in_u =
      def_to_intro
        (Weak c_zg_ap
          (inst (lo_class ctz) (inst (lo_class eApproxCls) thm_in_unary_union_iff)))
        (AndR th_zga_z_set th_zga_ex_y)
    val th_zga_in_trec =
      def_to_intro (Weak c_zg_ap th_z_in_trec_iff_u) th_zga_in_u
    val th_g_sub_trec_in_ctx =
      def_to_intro
        (Weak c_ap_Gg (inst (lo_class eTRecG) (inst (lo_class ctg) (Thm.SubDef vX vY vz))))
        (close_forall vz th_zga_in_trec)
    val eRXB = eRestrict (ctX, ctB)
    val eRYB = eRestrict (ctY, ctB)
    val ePr1z = ePr1 ctz
    val eValX_pr1 = EInject (CHValOf (ctX, ePr1z))
    val eValY_pr1 = EInject (CHValOf (ctY, ePr1z))
    val eValX_C = EInject (CHValOf (ctX, ctC))
    val eValY_C = EInject (CHValOf (ctY, ctC))
    val fm_rel_coh_XYB =
      Fora (TyVariable_id (vz, TClass))
        (Impl
          (Eq eValX_pr1 eValY_pr1)
          (Iff (In ctz ctX) (In ctz ctY)))
    val fm_all_C_in_B_eq =
      Fora (TyVariable_id (vC, TClass))
        (Impl (In ctC ctB) (Eq eValX_C eValY_C))
    val fm_req_hyp = And fm_rel_coh_XYB fm_all_C_in_B_eq
    val c_req = ctx1 fm_req_hyp
    val th_req_id = Ident Fau fm_req_hyp
    val th_req_coh = and_elim1_I th_req_id
    val th_req_all_C = and_elim2_I th_req_id
    (* Restrict(X, B) c= Restrict(Y, B) *)
    val fm_z_in_RXB = In ctz eRXB
    val c_zRXB = Ctx_EQuote (XCtx_of_formulas [fm_z_in_RXB, fm_req_hyp])
    val th_zrx_in = InCtx c_req (Ident Fau fm_z_in_RXB)
    val th_zrx_unf =
      def_to_elim
        (Weak c_zRXB
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctX) th_in_restrict_iff))))
        th_zrx_in
    val th_zrx_in_X = and_elim1_I th_zrx_unf
    val th_zrx_pr1_B = and_elim2_I th_zrx_unf
    val th_zrx_val_eq =
      MP th_zrx_pr1_B
         (inst (lo_class ePr1z) (Weak (ctx1 fm_z_in_RXB) th_req_all_C))
    val th_zrx_iff_XY =
      MP th_zrx_val_eq
         (inst (lo_class ctz) (Weak (ctx1 fm_z_in_RXB) th_req_coh))
    val th_zrx_in_Y = def_to_elim th_zrx_iff_XY th_zrx_in_X
    val th_zrx_in_RYB =
      def_to_intro
        (Weak c_zRXB
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctY) th_in_restrict_iff))))
        (AndR th_zrx_in_Y th_zrx_pr1_B)
    val th_req_RXB_sub_RYB =
      def_to_intro
        (Weak c_req (inst (lo_class eRYB) (inst (lo_class eRXB) (Thm.SubDef vU vV vz))))
        (close_forall vz th_zrx_in_RYB)
    (* Restrict(Y, B) c= Restrict(X, B) *)
    val fm_z_in_RYB = In ctz eRYB
    val c_zRYB = Ctx_EQuote (XCtx_of_formulas [fm_z_in_RYB, fm_req_hyp])
    val th_zry_in = InCtx c_req (Ident Fau fm_z_in_RYB)
    val th_zry_unf =
      def_to_elim
        (Weak c_zRYB
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctY) th_in_restrict_iff))))
        th_zry_in
    val th_zry_in_Y = and_elim1_I th_zry_unf
    val th_zry_pr1_B = and_elim2_I th_zry_unf
    val th_zry_val_eq =
      MP th_zry_pr1_B
         (inst (lo_class ePr1z) (Weak (ctx1 fm_z_in_RYB) th_req_all_C))
    val th_zry_iff_XY =
      MP th_zry_val_eq
         (inst (lo_class ctz) (Weak (ctx1 fm_z_in_RYB) th_req_coh))
    val th_zry_in_X = def_to_intro th_zry_iff_XY th_zry_in_Y
    val th_zry_in_RXB =
      def_to_intro
        (Weak c_zRYB
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctX) th_in_restrict_iff))))
        (AndR th_zry_in_X th_zry_pr1_B)
    val th_req_RYB_sub_RXB =
      def_to_intro
        (Weak c_req (inst (lo_class eRXB) (inst (lo_class eRYB) (Thm.SubDef vU vV vz))))
        (close_forall vz th_zry_in_RXB)
    val th_req_RXB_eq_RYB =
      def_to_intro
        (Weak c_req (inst (lo_class eRYB) (inst (lo_class eRXB) (Thm.EqDef vU vV))))
        (AndR th_req_RXB_sub_RYB th_req_RYB_sub_RXB)
    val th_restrict_eq_from_below =
      close_forall_direct vX
        (close_forall_direct vY (close_forall vB th_req_RXB_eq_RYB))
    (* 5. Entry thm_transfinite_approx_coherence (Step 1 â Coherence of Approximations):
          First prove the single-step lemma `thm_transfinite_approx_coherence_step`,
          and then discharge `Restrict(g, B) = Restrict(h, B)` by genuine transfinite
          epsilon-induction (`EpsIndAx`) on `Dom(g) n Dom(h)`! *)
    val eDomg = EInject (CHDom ctg)
    val eDomh = EInject (CHDom cth)
    val eDomInter = EInject (CHBinInter (eDomg, eDomh))
    val eRgB = eRestrict (ctg, ctB)
    val eRhB = eRestrict (cth, ctB)
    val egB = EInject (CHValOf (ctg, ctB))
    val ehB = EInject (CHValOf (cth, ctB))
    val eG_RgB = EInject (CHValOf (ctG, eRgB))
    val fm_ap_g = fmTransfiniteApprox (ctG, ctg)
    val fm_ap_h = fmTransfiniteApprox (ctG, cth)
    val fm_B_in_inter = In ctB eDomInter
    val fm_Rg_eq_Rh = Eq eRgB eRhB
    val fm_coh_hyp =
      And fm_ap_g (And fm_ap_h (And fm_B_in_inter fm_Rg_eq_Rh))
    val c_coh = ctx1 fm_coh_hyp
    val th_coh_id = Ident Fau fm_coh_hyp
    val th_coh_ap_g = and_elim1_I th_coh_id
    val th_coh_rest1 = and_elim2_I th_coh_id
    val th_coh_ap_h = and_elim1_I th_coh_rest1
    val th_coh_rest2 = and_elim2_I th_coh_rest1
    val th_coh_B_inter = and_elim1_I th_coh_rest2
    val th_coh_Rg_eq_Rh = and_elim2_I th_coh_rest2
    val th_coh_B_both =
      def_to_elim
        (Weak c_coh
          (inst (lo_class ctB) (inst (lo_class eDomh) (inst (lo_class eDomg) thm_in_bininter_iff))))
        th_coh_B_inter
    val th_coh_B_in_Domg = and_elim1_I th_coh_B_both
    val th_coh_B_in_Domh = and_elim2_I th_coh_B_both
    val th_coh_ap_g_unf =
      def_to_elim
        (Weak c_coh (inst (lo_class ctg) (inst (lo_class ctG) th_def_approx)))
        th_coh_ap_g
    val th_coh_g_law = and_elim2_I (and_elim2_I th_coh_ap_g_unf)
    val th_coh_ap_h_unf =
      def_to_elim
        (Weak c_coh (inst (lo_class cth) (inst (lo_class ctG) th_def_approx)))
        th_coh_ap_h
    val th_coh_h_law = and_elim2_I (and_elim2_I th_coh_ap_h_unf)
    val th_RgB_eq_self = Weak c_coh (inst (lo_class eRgB) thm_eq_refl)
    val th_coh_gB_eq_GRgB =
      MP (AndR th_coh_B_in_Domg th_RgB_eq_self)
         (inst (lo_class eRgB) (inst (lo_class ctB) th_coh_g_law))
    val th_coh_hB_eq_GRgB =
      MP (AndR th_coh_B_in_Domh th_coh_Rg_eq_Rh)
         (inst (lo_class eRgB) (inst (lo_class ctB) th_coh_h_law))
    val th_coh_GRgB_eq_hB =
      MP th_coh_hB_eq_GRgB
         (Weak c_coh (inst (lo_class eG_RgB) (inst (lo_class ehB) thm_eq_sym)))
    val th_coh_gB_eq_hB =
      MP (AndR th_coh_gB_eq_GRgB th_coh_GRgB_eq_hB)
         (Weak c_coh
           (inst (lo_class ehB) (inst (lo_class eG_RgB) (inst (lo_class egB) thm_eq_trans))))
    val th_coh_concl = AndR th_coh_gB_eq_GRgB th_coh_gB_eq_hB
    val th_transfinite_approx_coherence_step =
      close_forall_direct vG
        (close_forall_direct vg
          (close_forall_direct vh (close_forall vB th_coh_concl)))
    (* Full EpsIndAx proof of Step 1 (`thm_transfinite_approx_coherence`):
       Define K1 = { B : Class | (B in (Dom(g) n Dom(h))) -> (valOf(g, B) = valOf(h, B)) }.
       Using transitivity of Dom(g) n Dom(h) (since Dom(g), Dom(h) in ON are ordinals),
       prove Pow(K1) c= K1, apply EpsIndAx K1 to get V c= K1, and conclude for any
       A in Dom(g) n Dom(h) that Restrict(g, A) = Restrict(h, A),
       valOf(g, A) = valOf(G, Restrict(g, A)), and valOf(g, A) = valOf(h, A)
       WITHOUT assuming Restrict(g, A) = Restrict(h, A) in the hypothesis! *)
    val fm_rel_coh_gh_allB =
      Fora (TyVariable_id (vz, TClass))
        (Impl
          (Eq (EInject (CHValOf (ctg, ePr1z)))
              (EInject (CHValOf (cth, ePr1z))))
          (Iff (In ctz ctg) (In ctz cth)))
    val fm_A_in_inter = In ctA eDomInter
    val fm_full_coh_hyp =
      And fm_ap_g (And fm_ap_h (And fm_rel_coh_gh_allB fm_A_in_inter))
    val c_fcoh = ctx1 fm_full_coh_hyp
    val th_fc_id = Ident Fau fm_full_coh_hyp
    val th_fc_ap_g = and_elim1_I th_fc_id
    val th_fc_rest1 = and_elim2_I th_fc_id
    val th_fc_ap_h = and_elim1_I th_fc_rest1
    val th_fc_rest2 = and_elim2_I th_fc_rest1
    val th_fc_rel_coh = and_elim1_I th_fc_rest2
    val th_fc_A_inter = and_elim2_I th_fc_rest2
    (* Prove Dom(g) n Dom(h) is transitive *)
    val th_fc_ap_g_unf =
      def_to_elim (Weak c_fcoh (inst (lo_class ctg) (inst (lo_class ctG) th_def_approx))) th_fc_ap_g
    val th_fc_Domg_in_On = and_elim1_I (and_elim2_I th_fc_ap_g_unf)
    val th_fc_Domg_ord =
      MP th_fc_Domg_in_On (Weak c_fcoh (inst (lo_class eDomg) thm_in_on_to_ordinal))
    val th_fc_Domg_tr =
      and_elim1_I
        (def_to_elim (Weak c_fcoh (inst (lo_class eDomg) (Thm.OrdDef vA vX))) th_fc_Domg_ord)
    val th_fc_ap_h_unf =
      def_to_elim (Weak c_fcoh (inst (lo_class cth) (inst (lo_class ctG) th_def_approx))) th_fc_ap_h
    val th_fc_Domh_in_On = and_elim1_I (and_elim2_I th_fc_ap_h_unf)
    val th_fc_Domh_ord =
      MP th_fc_Domh_in_On (Weak c_fcoh (inst (lo_class eDomh) thm_in_on_to_ordinal))
    val th_fc_Domh_tr =
      and_elim1_I
        (def_to_elim (Weak c_fcoh (inst (lo_class eDomh) (Thm.OrdDef vA vX))) th_fc_Domh_ord)
    val th_fc_DomInter_tr =
      MP (AndR th_fc_Domg_tr th_fc_Domh_tr)
         (Weak c_fcoh (inst (lo_class eDomh) (inst (lo_class eDomg) thm_bininter_transitive)))
    (* Define K1 = { B : Class | (B in (Dom(g) n Dom(h))) -> (valOf(g, B) = valOf(h, B)) } *)
    val fm_K1_body = Impl fm_B_in_inter (Eq egB ehB)
    val b_K1 = (ClassBound vB fm_K1_body)
    val eK1 = CKappa (b_K1)
    val ePowK1 = EInject (CHPower eK1)
    val th_fa_B_K1_iff = close_forall_direct vB (ComprIff b_K1)
    val th_C_in_K1_iff = inst (lo_class ctC) th_fa_B_K1_iff
    (* Show [B in Pow(K1), fm_full_coh_hyp] |- B in K1 *)
    val fm_B_in_PowK1 = In ctB ePowK1
    val c_BPowK1 = Ctx_EQuote (XCtx_of_formulas [fm_B_in_PowK1, fm_full_coh_hyp])
    val th_bpk1_in = InCtx c_fcoh (Ident Fau fm_B_in_PowK1)
    val th_bpk1_unf =
      def_to_elim
        (Weak c_BPowK1 (inst (lo_class ctB) (inst (lo_class eK1) thm_in_power_iff)))
        th_bpk1_in
    val th_bpk1_B_set = and_elim1_I th_bpk1_unf
    val th_bpk1_B_sub_K1 = and_elim2_I th_bpk1_unf
    (* Assume B in Dom(g) n Dom(h); show for all C in B, valOf(g, C) = valOf(h, C) *)
    val c_Bint_BPowK1 = Ctx_EQuote (XCtx_of_formulas [fm_B_in_inter, fm_B_in_PowK1, fm_full_coh_hyp])
    val th_bb1_B_inter = InCtx c_BPowK1 (Ident Fau fm_B_in_inter)
    val th_bb1_Inter_tr_unf =
      def_to_elim
        (Weak c_Bint_BPowK1 (inst (lo_class eDomInter) (Thm.TransDef vA vX)))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_inter, fm_B_in_PowK1])) th_fc_DomInter_tr)
    val th_bb1_B_sub_Inter = MP th_bb1_B_inter (inst (lo_class ctB) th_bb1_Inter_tr_unf)
    val fm_C_in_B = In ctC ctB
    val c_CB_Bint = Ctx_EQuote (XCtx_of_formulas [fm_C_in_B, fm_B_in_inter, fm_B_in_PowK1, fm_full_coh_hyp])
    val th_cb1_C_in_B = InCtx c_Bint_BPowK1 (Ident Fau fm_C_in_B)
    val th_cb1_B_sub_Inter_unf =
      def_to_elim
        (Weak c_CB_Bint (inst (lo_class eDomInter) (inst (lo_class ctB) (Thm.SubDef vX vY va))))
        (Weak (ctx1 fm_C_in_B) th_bb1_B_sub_Inter)
    val th_cb1_C_in_Inter = MP th_cb1_C_in_B (inst (lo_class ctC) th_cb1_B_sub_Inter_unf)
    val th_cb1_B_sub_K1_unf =
      def_to_elim
        (Weak c_CB_Bint (inst (lo_class eK1) (inst (lo_class ctB) (Thm.SubDef vX vY va))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_C_in_B, fm_B_in_inter])) th_bpk1_B_sub_K1)
    val th_cb1_C_in_K1 = MP th_cb1_C_in_B (inst (lo_class ctC) th_cb1_B_sub_K1_unf)
    val th_cb1_K1_imp =
      and_elim2_I (def_to_elim (Weak c_CB_Bint th_C_in_K1_iff) th_cb1_C_in_K1)
    val th_cb1_gC_eq_hC = MP th_cb1_C_in_Inter th_cb1_K1_imp
    val th_bb1_all_C_eq = close_forall vC th_cb1_gC_eq_hC
    (* Deduce Restrict(g, B) = Restrict(h, B) from th_restrict_eq_from_below *)
    val th_bb1_rel_coh_B =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_inter, fm_B_in_PowK1])) th_fc_rel_coh
    val th_bb1_RgB_eq_RhB =
      MP (AndR th_bb1_rel_coh_B th_bb1_all_C_eq)
         (Weak c_Bint_BPowK1
           (inst (lo_class ctB) (inst (lo_class cth) (inst (lo_class ctg) th_restrict_eq_from_below))))
    (* Apply th_transfinite_approx_coherence_step to get valOf(g, B) = valOf(h, B) *)
    val th_bb1_step_hyp =
      AndR (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_inter, fm_B_in_PowK1])) th_fc_ap_g)
           (AndR (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_inter, fm_B_in_PowK1])) th_fc_ap_h)
                 (AndR th_bb1_B_inter th_bb1_RgB_eq_RhB))
    val th_bb1_gB_eq_hB =
      and_elim2_I
        (MP th_bb1_step_hyp
            (Weak c_Bint_BPowK1
              (inst (lo_class ctB)
                (inst (lo_class cth)
                  (inst (lo_class ctg)
                    (inst (lo_class ctG) th_transfinite_approx_coherence_step))))))
    val th_bpk1_K1_body = ImplR th_bb1_gB_eq_hB
    val th_bpk1_B_in_K1 =
      def_to_intro
        (Weak c_BPowK1 (ComprIff b_K1))
        (AndR th_bpk1_B_set th_bpk1_K1_body)
    val th_fc_PowK1_sub_K1 =
      def_to_intro
        (Weak c_fcoh (inst (lo_class eK1) (inst (lo_class ePowK1) (Thm.SubDef vX vY vB))))
        (close_forall vB th_bpk1_B_in_K1)
    (* Apply EpsIndAx eK1: (Pow(K1) c= K1) -> (V c= K1) *)
    val th_fc_V_sub_K1 =
      MP th_fc_PowK1_sub_K1 (Weak c_fcoh (EpsIndAx eK1))
    val th_fc_V_sub_K1_unf =
      def_to_elim
        (Weak c_fcoh (inst (lo_class eK1) (inst (lo_class eSets) (Thm.SubDef vX vY va))))
        th_fc_V_sub_K1
    (* Use V c= K1 to show for all C in A, valOf(g, C) = valOf(h, C) *)
    val th_fc_A_sub_Inter =
      MP th_fc_A_inter
         (inst (lo_class ctA)
           (def_to_elim (Weak c_fcoh (inst (lo_class eDomInter) (Thm.TransDef vA vX))) th_fc_DomInter_tr))
    val fm_C_in_A = In ctC ctA
    val c_CA_fcoh = Ctx_EQuote (XCtx_of_formulas [fm_C_in_A, fm_full_coh_hyp])
    val th_ca1_C_in_A = InCtx c_fcoh (Ident Fau fm_C_in_A)
    val th_ca1_A_sub_Inter_unf =
      def_to_elim
        (Weak c_CA_fcoh (inst (lo_class eDomInter) (inst (lo_class ctA) (Thm.SubDef vX vY va))))
        (Weak (ctx1 fm_C_in_A) th_fc_A_sub_Inter)
    val th_ca1_C_in_Inter = MP th_ca1_C_in_A (inst (lo_class ctC) th_ca1_A_sub_Inter_unf)
    val th_ca1_C_set = in_to_set ctC ctA th_ca1_C_in_A
    val th_ca1_C_in_V = set_to_in_V ctC th_ca1_C_set
    val th_ca1_C_in_K1 =
      MP th_ca1_C_in_V (inst (lo_class ctC) (Weak (ctx1 fm_C_in_A) th_fc_V_sub_K1_unf))
    val th_ca1_K1_imp =
      and_elim2_I (def_to_elim (Weak c_CA_fcoh th_C_in_K1_iff) th_ca1_C_in_K1)
    val th_ca1_gC_eq_hC = MP th_ca1_C_in_Inter th_ca1_K1_imp
    val th_fc_all_C_in_A_eq = close_forall vC th_ca1_gC_eq_hC
    val th_fc_rel_coh_A = th_fc_rel_coh
    val th_fc_RgA_eq_RhA =
      MP (AndR th_fc_rel_coh_A th_fc_all_C_in_A_eq)
         (Weak c_fcoh
           (inst (lo_class ctA) (inst (lo_class cth) (inst (lo_class ctg) th_restrict_eq_from_below))))
    val th_fc_step_at_A =
      MP (AndR th_fc_ap_g (AndR th_fc_ap_h (AndR th_fc_A_inter th_fc_RgA_eq_RhA)))
         (Weak c_fcoh
           (inst (lo_class ctA)
             (inst (lo_class cth)
               (inst (lo_class ctg)
                 (inst (lo_class ctG) th_transfinite_approx_coherence_step)))))
    val th_fc_full_concl = AndR th_fc_RgA_eq_RhA th_fc_step_at_A
    val th_transfinite_approx_coherence =
      close_forall_direct vG
        (close_forall_direct vg
          (close_forall_direct vh (close_forall vA th_fc_full_concl)))
    val eFA = EInject (CHValOf (ctF, ctA))
    val ehA = EInject (CHValOf (cth, ctA))
    val eRFA = eRestrict (ctF, ctA)
    val eRhA = eRestrict (cth, ctA)
    val eG_RFA = EInject (CHValOf (ctG, eRFA))
    val eFB = EInject (CHValOf (ctF, ctB))
    val ehB_var = EInject (CHValOf (cth, ctB))
    val eRFB = eRestrict (ctF, ctB)
    val fm_ex_h_body_B =
      And fm_ap_h
          (And (In ctB eDomh)
               (And (Eq eFB ehB_var) (Eq eRFB eRhB)))
    val fm_ex_h_B = Exis (TyVariable_id (vh, TClass)) fm_ex_h_body_B
    val fm_all_B_approx =
      Fora (TyVariable_id (vB, TClass)) (Impl (In ctB eOn) fm_ex_h_B)
    val fm_A_in_On = In ctA eOn
    val fm_trec_hyp = And fm_all_B_approx fm_A_in_On
    val c_trec = ctx1 fm_trec_hyp
    val th_tr_id = Ident Fau fm_trec_hyp
    val th_tr_all_B = and_elim1_I th_tr_id
    val th_tr_A_in_On = and_elim2_I th_tr_id
    val th_tr_ex_h_A =
      MP th_tr_A_in_On (inst (lo_class ctA) th_tr_all_B)
    val fm_ex_h_body_A =
      And fm_ap_h
          (And (In ctA eDomh)
               (And (Eq eFA ehA) (Eq eRFA eRhA)))
    val c_hA_trec = Ctx_EQuote (XCtx_of_formulas [fm_ex_h_body_A, fm_trec_hyp])
    val th_hA_id = InCtx c_trec (Ident Fau fm_ex_h_body_A)
    val th_hA_ap = and_elim1_I th_hA_id
    val th_hA_rest1 = and_elim2_I th_hA_id
    val th_hA_A_in_Domh = and_elim1_I th_hA_rest1
    val th_hA_rest2 = and_elim2_I th_hA_rest1
    val th_hA_FA_eq_hA = and_elim1_I th_hA_rest2
    val th_hA_RFA_eq_RhA = and_elim2_I th_hA_rest2
    val th_hA_ap_unf =
      def_to_elim
        (Weak c_hA_trec (inst (lo_class cth) (inst (lo_class ctG) th_def_approx)))
        th_hA_ap
    val th_hA_law = and_elim2_I (and_elim2_I th_hA_ap_unf)
    val th_hA_hA_eq_GRFA =
      MP (AndR th_hA_A_in_Domh th_hA_RFA_eq_RhA)
         (inst (lo_class eRFA) (inst (lo_class ctA) th_hA_law))
    val th_hA_FA_eq_GRFA =
      MP (AndR th_hA_FA_eq_hA th_hA_hA_eq_GRFA)
         (Weak c_hA_trec
           (inst (lo_class eG_RFA) (inst (lo_class ehA) (inst (lo_class eFA) thm_eq_trans))))
    val th_tr_FA_eq_GRFA =
      MP th_tr_ex_h_A
         (ImplR (ExisL (Fm_EQuote fm_ex_h_body_A) vh vh TClass th_hA_FA_eq_GRFA))
    val th_ap_set_and_sub_impl =
      ImplR (AndR th_g_is_set_from_ap th_g_sub_trec_in_ctx)
    val th_tr_eq_impl = ImplR th_tr_FA_eq_GRFA
    val th_transfinite_recursion_equation =
      close_forall_direct vG
        (close_forall_direct vg
          (close_forall_direct vF
            (close_forall_direct vA (AndR th_ap_set_and_sub_impl th_tr_eq_impl))))
in
val thm_restrict_eq_from_below = th_restrict_eq_from_below;
val thm_transfinite_approx_coherence_step = th_transfinite_approx_coherence_step;
val thm_transfinite_approx_coherence = th_transfinite_approx_coherence;
val thm_transfinite_recursion_equation = th_transfinite_recursion_equation;
end;

val thm_transfinite_approx_coherence =
  Thm.name_theorem "thm_transfinite_approx_coherence"
    (EqSubst.fold_with fold_graph_agree thm_transfinite_approx_coherence);  (* #8220: cited by name *)

val thm_transfinite_recursion_equation = Thm.name_theorem "thm_transfinite_recursion_equation" thm_transfinite_recursion_equation;  (* #8220: cited by name *)

val () = List.app (verified_twice "a theorem of recursion_coherence.ML is not proved again")
  [thm_restrict_eq_from_below,
   thm_transfinite_approx_coherence_step,
   thm_transfinite_approx_coherence,
   thm_transfinite_recursion_equation];
