(* The stages V(A) by recursion on the ordinals. *)
use "mktd1/library/empty_set.ML";
use "mktd1/library/family_equality.ML";
use "mktd1/library/power_class_congruence.ML";

fun eVonNeumannStepG (f_t: Class.Expression) : Class.Expression =
  EInject (HC (CpSymbol (
    "VonNeumannStepG",
    false,
    [EInject (HLO (VClass f_t))]
  )));

val def_von_neumann_step_g_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    PedestalDefinitions.new_class_definition {
      name = "def_von_neumann_step_generator",
      params = [vF],
      extra_bound = [vy, vb],
      lhs = fn [f_fn] => eVonNeumannStepG f_fn
             | _ => raise (excErr "def_von_neumann_step_generator: arity mismatch"),
      rhs = fn [f_fn] => (fn [Y, B] =>
        let
          val eY = EVar Y
          val eB = EVar B
          val eDomf = EInject (CHDom f_fn)
          val ePowVal = EInject (CHPower (EInject (CHValOf (f_fn, eB))))
        in
          EInject (CHUnion (
            EInject (HC (CpKappa (ClassBound Y (Exis (TyVariable_id (B, TClass))
                (And (In eB eDomf) (Eq eY ePowVal))))))
          ))
        end
       | _ => raise (excErr "def_von_neumann_step_generator: extra_bound mismatch"))
       | _ => raise (excErr "def_von_neumann_step_generator: params mismatch")
    }
  end;

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_def_vn_g = Thm.PedestalDef def_von_neumann_step_g_cert [vf, vy, vb]
in
val def_von_neumann_step_g_instance = th_def_vn_g;
end;

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_def_vn_g = def_von_neumann_step_g_instance
    val th_power_cong = thm_power_cong
    (* 8. Base Case of VonNeumannStepG:
          forall f, (forall b, ~(b in Dom(f))) -> (VonNeumannStepG(f) = emptyset) *)
    val eDomf = EInject (CHDom ctf)
    val eStepGf = eVonNeumannStepG ctf
    val efB = EInject (CHValOf (ctf, ctb))
    val ePow_fB = EInject (CHPower efB)
    val fm_B_in_Domf_and_Y = And (In ctb eDomf) (Eq cty ePow_fB)
    val fm_ex_B_step = Exis (TyVariable_id (vb, TClass)) fm_B_in_Domf_and_Y
    val b_step_fam = (ClassBound vy fm_ex_B_step)
    val eStepFam = CKappa (b_step_fam)
    val eUnionStepFam = EInject (CHUnion eStepFam)
    val fm_dom_empty = Fora (TyVariable_id (vb, TClass)) (Neg (In ctb eDomf))
    val c_dom_emp = ctx1 fm_dom_empty
    val th_vn_g_f = inst (lo_class ctf) th_def_vn_g
    val th_lis_vng =
      inst (lo_class eUnionStepFam) (inst (lo_class eStepGf) (LeftInSound vX vY vz))
    val th_w_in_vng_iff_u =
      inst (lo_class ctw) (MP th_vn_g_f th_lis_vng)
    val fm_w_in_vng = In ctw eStepGf
    val c_wvng_emp = Ctx_EQuote (XCtx_of_formulas [fm_w_in_vng, fm_dom_empty])
    val th_wve_in_vng = InCtx c_dom_emp (Ident Fau fm_w_in_vng)
    val th_wve_in_u =
      def_to_elim (Weak c_wvng_emp th_w_in_vng_iff_u) th_wve_in_vng
    val th_wve_ex_y =
      and_elim2_I
        (def_to_elim
          (Weak c_wvng_emp (inst (lo_class ctw) (inst (lo_class eStepFam) thm_in_unary_union_iff)))
          th_wve_in_u)
    (* First show eStepFam c= emptyset under fm_dom_empty using ComprIff b_step_fam on y *)
    val fm_Y_in_sfam = In cty eStepFam
    val c_Ysf_emp = Ctx_EQuote (XCtx_of_formulas [fm_Y_in_sfam, fm_dom_empty])
    val th_Ysf_in = InCtx c_dom_emp (Ident Fau fm_Y_in_sfam)
    val th_Ysf_ex_B =
      and_elim2_I (def_to_elim (Weak c_Ysf_emp (ComprIff b_step_fam)) th_Ysf_in)
    val c_Bdom_Y_emp = Ctx_EQuote (XCtx_of_formulas [fm_B_in_Domf_and_Y, fm_Y_in_sfam, fm_dom_empty])
    val th_Bdom_Y_id = InCtx c_Ysf_emp (Ident Fau fm_B_in_Domf_and_Y)
    val th_Bdom_Y_in = and_elim1_I th_Bdom_Y_id
    val th_Bdom_Y_all_neg =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_Domf_and_Y, fm_Y_in_sfam]))
           (Ident Fau fm_dom_empty)
    val th_Bdom_Y_neg = inst (lo_class ctb) th_Bdom_Y_all_neg
    val th_Bdom_Y_bot =
      MP th_Bdom_Y_in (MP th_Bdom_Y_neg (A9 c_Bdom_Y_emp (In ctb eDomf)))
    val th_Bdom_Y_in_emp =
      MP th_Bdom_Y_bot (A11 c_Bdom_Y_emp (In cty eEmptySet))
    val th_Ysf_in_emp =
      MP th_Ysf_ex_B
         (ImplR (ExisL (Fm_EQuote fm_B_in_Domf_and_Y) vb vb TClass th_Bdom_Y_in_emp))
    val th_sfam_sub_emp =
      def_to_intro
        (Weak c_dom_emp (inst (lo_class eEmptySet) (inst (lo_class eStepFam) (Thm.SubDef vX vZ vy))))
        (close_forall vy th_Ysf_in_emp)
    (* Inside exists y: [y in eStepFam /\ w in y, fm_w_in_vng, fm_dom_empty] |- w in emptyset *)
    val fm_y_in_sfam_and_wy = And (In cty eStepFam) (In ctw cty)
    val c_ysf_emp = Ctx_EQuote (XCtx_of_formulas [fm_y_in_sfam_and_wy, fm_w_in_vng, fm_dom_empty])
    val th_ysf_id = InCtx c_wvng_emp (Ident Fau fm_y_in_sfam_and_wy)
    val th_ysf_in_sfam = and_elim1_I th_ysf_id
    val th_ysf_sfam_sub_emp_unf =
      def_to_elim
        (Weak c_ysf_emp (inst (lo_class eEmptySet) (inst (lo_class eStepFam) (Thm.SubDef vX vZ va))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_y_in_sfam_and_wy, fm_w_in_vng])) th_sfam_sub_emp)
    val th_ysf_y_in_emp = MP th_ysf_in_sfam (inst (lo_class cty) th_ysf_sfam_sub_emp_unf)
    val th_ysf_not_y_emp =
      Weak c_ysf_emp (inst (lo_class cty) thm_not_in_emptyset)
    val th_ysf_bot =
      MP th_ysf_y_in_emp (MP th_ysf_not_y_emp (A9 c_ysf_emp (In cty eEmptySet)))
    val th_ysf_w_in_emp =
      MP th_ysf_bot (A11 c_ysf_emp (In ctw eEmptySet))
    val th_wve_w_in_emp =
      MP th_wve_ex_y
         (ImplR (ExisL (Fm_EQuote fm_y_in_sfam_and_wy) vy vy TClass th_ysf_w_in_emp))
    val th_vng_sub_emp =
      def_to_intro
        (Weak c_dom_emp (inst (lo_class eEmptySet) (inst (lo_class eStepGf) (Thm.SubDef vX vY vw))))
        (close_forall vw th_wve_w_in_emp)
    val th_vng_eq_emp =
      MP th_vng_sub_emp
         (Weak c_dom_emp (inst (lo_class eStepGf) thm_subclass_emptyset_to_eq_emptyset))
    val th_von_neumann_step_g_empty = close_forall vf th_vng_eq_emp
    (* 9. Entry thm_von_neumann_hierarchy_by_transfinite_recursion:
          First prove `thm_von_neumann_step_g_on_stage`:
            forall f V A,
              ((Dom(f) = A) /\
               (forall b, ((b in A) -> (valOf(f, b) = valOf(V, b))))) ->
              (VonNeumannStepG(f) =
               U { y : Class | exists b, ((b in A) /\ (y = Pow(valOf(V, b)))) })
          by unfolding def_von_neumann_step_generator and applying `thm_power_cong`
          (Pow(valOf(f, b)) = Pow(valOf(V, b))), and then combine with
          valOf(V, A) = VonNeumannStepG(f) without assuming the unfolded equality! *)
    val eVA = EInject (CHValOf (ctV, ctA))
    val eVB = EInject (CHValOf (ctV, ctb))
    val ePow_VB = EInject (CHPower eVB)
    val fm_B_in_A_and_Y = And (In ctb ctA) (Eq cty ePow_VB)
    val fm_ex_B_stage = Exis (TyVariable_id (vb, TClass)) fm_B_in_A_and_Y
    val b_vn_stage_A = (ClassBound vy fm_ex_B_stage)
    val eStageFam = CKappa (b_vn_stage_A)
    val eUnionPowVB = EInject (CHUnion eStageFam)
    val fm_Domf_eq_A = Eq eDomf ctA
    val fm_f_agrees_V =
      Fora (TyVariable_id (vb, TClass))
        (Impl (In ctb ctA) (Eq efB eVB))
    val fm_vng_stage_hyp = And fm_Domf_eq_A fm_f_agrees_V
    val c_vngs = ctx1 fm_vng_stage_hyp
    val th_vngs_id = Ident Fau fm_vng_stage_hyp
    val th_vngs_dom_eq = and_elim1_I th_vngs_id
    val th_vngs_agree = and_elim2_I th_vngs_id
    val th_lis_dom_A =
      inst (lo_class ctA) (inst (lo_class eDomf) (LeftInSound vX vY vz))
    val th_vngs_fa_z_dom = MP th_vngs_dom_eq (Weak c_vngs th_lis_dom_A)
    (* Show eStepFam c= eStageFam under fm_vng_stage_hyp *)
    val c_Ysf_vngs = Ctx_EQuote (XCtx_of_formulas [fm_Y_in_sfam, fm_vng_stage_hyp])
    val th_Ysv1_in = InCtx c_vngs (Ident Fau fm_Y_in_sfam)
    val th_Ysv1_unf = def_to_elim (Weak c_Ysf_vngs (ComprIff b_step_fam)) th_Ysv1_in
    val th_Ysv1_set = and_elim1_I th_Ysv1_unf
    val th_Ysv1_ex_B = and_elim2_I th_Ysv1_unf
    val th_eq_trans_PQR =
      close_forall_direct vP
        (close_forall_direct vQ
          (close_forall_direct vR
            (inst (lo_class ctR) (inst (lo_class ctQ) (inst (lo_class ctP) thm_eq_trans)))))
    val c_Bdom_vngs = Ctx_EQuote (XCtx_of_formulas [fm_B_in_Domf_and_Y, fm_Y_in_sfam, fm_vng_stage_hyp])
    val th_bdv1_id = InCtx c_Ysf_vngs (Ident Fau fm_B_in_Domf_and_Y)
    val th_bdv1_B_dom = and_elim1_I th_bdv1_id
    val th_bdv1_Y_eq_pfB = and_elim2_I th_bdv1_id
    val th_bdv1_B_in_A =
      def_to_elim
        (inst (lo_class ctb)
          (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_Domf_and_Y, fm_Y_in_sfam])) th_vngs_fa_z_dom))
        th_bdv1_B_dom
    val th_bdv1_fB_eq_VB =
      MP th_bdv1_B_in_A
         (inst (lo_class ctb)
           (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_Domf_and_Y, fm_Y_in_sfam])) th_vngs_agree))
    val th_bdv1_pfB_eq_pVB =
      MP th_bdv1_fB_eq_VB
         (Weak c_Bdom_vngs (inst (lo_class eVB) (inst (lo_class efB) th_power_cong)))
    val th_bdv1_Y_eq_pVB =
      MP (AndR th_bdv1_Y_eq_pfB th_bdv1_pfB_eq_pVB)
         (Weak c_Bdom_vngs
           (inst (lo_class ePow_VB) (inst (lo_class ePow_fB) (inst (lo_class cty) th_eq_trans_PQR))))
    val th_bdv1_ex_B_stage =
      ExisR (Fm_EQuote fm_B_in_A_and_Y) (lo_class ctb) vb
        (AndR th_bdv1_B_in_A th_bdv1_Y_eq_pVB)
    val th_Ysv1_ex_B_stage =
      MP th_Ysv1_ex_B
         (ImplR (ExisL (Fm_EQuote fm_B_in_Domf_and_Y) vb vb TClass th_bdv1_ex_B_stage))
    val th_Ysv1_in_stage =
      def_to_intro
        (Weak c_Ysf_vngs (ComprIff b_vn_stage_A))
        (AndR th_Ysv1_set th_Ysv1_ex_B_stage)
    val th_vngs_sfam_sub_stfam =
      def_to_intro
        (Weak c_vngs (inst (lo_class eStageFam) (inst (lo_class eStepFam) (Thm.SubDef vX vZ vy))))
        (close_forall vy th_Ysv1_in_stage)
    (* Show eStageFam c= eStepFam under fm_vng_stage_hyp *)
    val fm_Y_in_stfam = In cty eStageFam
    val c_Yst_vngs = Ctx_EQuote (XCtx_of_formulas [fm_Y_in_stfam, fm_vng_stage_hyp])
    val th_Ysv2_in = InCtx c_vngs (Ident Fau fm_Y_in_stfam)
    val th_Ysv2_unf = def_to_elim (Weak c_Yst_vngs (ComprIff b_vn_stage_A)) th_Ysv2_in
    val th_Ysv2_set = and_elim1_I th_Ysv2_unf
    val th_Ysv2_ex_B = and_elim2_I th_Ysv2_unf
    val c_BA_vngs = Ctx_EQuote (XCtx_of_formulas [fm_B_in_A_and_Y, fm_Y_in_stfam, fm_vng_stage_hyp])
    val th_bdv2_id = InCtx c_Yst_vngs (Ident Fau fm_B_in_A_and_Y)
    val th_bdv2_B_in_A = and_elim1_I th_bdv2_id
    val th_bdv2_Y_eq_pVB = and_elim2_I th_bdv2_id
    val th_bdv2_B_dom =
      def_to_intro
        (inst (lo_class ctb)
          (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_A_and_Y, fm_Y_in_stfam])) th_vngs_fa_z_dom))
        th_bdv2_B_in_A
    val th_bdv2_fB_eq_VB =
      MP th_bdv2_B_in_A
         (inst (lo_class ctb)
           (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_A_and_Y, fm_Y_in_stfam])) th_vngs_agree))
    val th_bdv2_VB_eq_fB =
      MP th_bdv2_fB_eq_VB
         (Weak c_BA_vngs (inst (lo_class eVB) (inst (lo_class efB) thm_eq_sym)))
    val th_bdv2_pVB_eq_pfB =
      MP th_bdv2_VB_eq_fB
         (Weak c_BA_vngs (inst (lo_class efB) (inst (lo_class eVB) th_power_cong)))
    val th_bdv2_Y_eq_pfB =
      MP (AndR th_bdv2_Y_eq_pVB th_bdv2_pVB_eq_pfB)
         (Weak c_BA_vngs
           (inst (lo_class ePow_fB) (inst (lo_class ePow_VB) (inst (lo_class cty) th_eq_trans_PQR))))
    val th_bdv2_ex_B_step =
      ExisR (Fm_EQuote fm_B_in_Domf_and_Y) (lo_class ctb) vb
        (AndR th_bdv2_B_dom th_bdv2_Y_eq_pfB)
    val th_Ysv2_ex_B_step =
      MP th_Ysv2_ex_B
         (ImplR (ExisL (Fm_EQuote fm_B_in_A_and_Y) vb vb TClass th_bdv2_ex_B_step))
    val th_Ysv2_in_step =
      def_to_intro
        (Weak c_Yst_vngs (ComprIff b_step_fam))
        (AndR th_Ysv2_set th_Ysv2_ex_B_step)
    val th_vngs_stfam_sub_sfam =
      def_to_intro
        (Weak c_vngs (inst (lo_class eStepFam) (inst (lo_class eStageFam) (Thm.SubDef vX vZ vy))))
        (close_forall vy th_Ysv2_in_step)
    (* Show VonNeumannStepG(f) = eUnionPowVB from eStepFam c= eStageFam and eStageFam c= eStepFam *)
    val c_wvng_s = Ctx_EQuote (XCtx_of_formulas [fm_w_in_vng, fm_vng_stage_hyp])
    val th_wvs1_in_vng = InCtx c_vngs (Ident Fau fm_w_in_vng)
    val th_wvs1_in_u = def_to_elim (Weak c_wvng_s th_w_in_vng_iff_u) th_wvs1_in_vng
    val th_wvs1_set_ex =
      def_to_elim
        (Weak c_wvng_s (inst (lo_class ctw) (inst (lo_class eStepFam) thm_in_unary_union_iff)))
        th_wvs1_in_u
    val th_wvs1_set = and_elim1_I th_wvs1_set_ex
    val th_wvs1_ex_y = and_elim2_I th_wvs1_set_ex
    val fm_y_in_stfam_and_wy = And (In cty eStageFam) (In ctw cty)
    val c_ysf_s1 = Ctx_EQuote (XCtx_of_formulas [fm_y_in_sfam_and_wy, fm_w_in_vng, fm_vng_stage_hyp])
    val th_ys1_id = InCtx c_wvng_s (Ident Fau fm_y_in_sfam_and_wy)
    val th_ys1_in_sfam = and_elim1_I th_ys1_id
    val th_ys1_wy = and_elim2_I th_ys1_id
    val th_ys1_sub_unf =
      def_to_elim
        (Weak c_ysf_s1 (inst (lo_class eStageFam) (inst (lo_class eStepFam) (Thm.SubDef vX vZ va))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_y_in_sfam_and_wy, fm_w_in_vng])) th_vngs_sfam_sub_stfam)
    val th_ys1_in_stfam = MP th_ys1_in_sfam (inst (lo_class cty) th_ys1_sub_unf)
    val th_ys1_ex_st =
      ExisR (Fm_EQuote fm_y_in_stfam_and_wy) (lo_class cty) vy
        (AndR th_ys1_in_stfam th_ys1_wy)
    val th_wvs1_ex_st =
      MP th_wvs1_ex_y
         (ImplR (ExisL (Fm_EQuote fm_y_in_sfam_and_wy) vy vy TClass th_ys1_ex_st))
    val th_wvs1_in_ust =
      def_to_intro
        (Weak c_wvng_s (inst (lo_class ctw) (inst (lo_class eStageFam) thm_in_unary_union_iff)))
        (AndR th_wvs1_set th_wvs1_ex_st)
    val th_vngs_vng_sub_ust =
      def_to_intro
        (Weak c_vngs (inst (lo_class eUnionPowVB) (inst (lo_class eStepGf) (Thm.SubDef vX vY vw))))
        (close_forall vw th_wvs1_in_ust)
    val fm_w_in_ust = In ctw eUnionPowVB
    val c_wust_s = Ctx_EQuote (XCtx_of_formulas [fm_w_in_ust, fm_vng_stage_hyp])
    val th_wvs2_in_ust = InCtx c_vngs (Ident Fau fm_w_in_ust)
    val th_wvs2_set_ex =
      def_to_elim
        (Weak c_wust_s (inst (lo_class ctw) (inst (lo_class eStageFam) thm_in_unary_union_iff)))
        th_wvs2_in_ust
    val th_wvs2_set = and_elim1_I th_wvs2_set_ex
    val th_wvs2_ex_y = and_elim2_I th_wvs2_set_ex
    val c_yst_s2 = Ctx_EQuote (XCtx_of_formulas [fm_y_in_stfam_and_wy, fm_w_in_ust, fm_vng_stage_hyp])
    val th_ys2_id = InCtx c_wust_s (Ident Fau fm_y_in_stfam_and_wy)
    val th_ys2_in_stfam = and_elim1_I th_ys2_id
    val th_ys2_wy = and_elim2_I th_ys2_id
    val th_ys2_sub_unf =
      def_to_elim
        (Weak c_yst_s2 (inst (lo_class eStepFam) (inst (lo_class eStageFam) (Thm.SubDef vX vZ va))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_y_in_stfam_and_wy, fm_w_in_ust])) th_vngs_stfam_sub_sfam)
    val th_ys2_in_sfam = MP th_ys2_in_stfam (inst (lo_class cty) th_ys2_sub_unf)
    val th_ys2_ex_sf =
      ExisR (Fm_EQuote fm_y_in_sfam_and_wy) (lo_class cty) vy
        (AndR th_ys2_in_sfam th_ys2_wy)
    val th_wvs2_ex_sf =
      MP th_wvs2_ex_y
         (ImplR (ExisL (Fm_EQuote fm_y_in_stfam_and_wy) vy vy TClass th_ys2_ex_sf))
    val th_wvs2_in_u =
      def_to_intro
        (Weak c_wust_s (inst (lo_class ctw) (inst (lo_class eStepFam) thm_in_unary_union_iff)))
        (AndR th_wvs2_set th_wvs2_ex_sf)
    val th_wvs2_in_vng =
      def_to_intro (Weak c_wust_s th_w_in_vng_iff_u) th_wvs2_in_u
    val th_vngs_ust_sub_vng =
      def_to_intro
        (Weak c_vngs (inst (lo_class eStepGf) (inst (lo_class eUnionPowVB) (Thm.SubDef vX vY vw))))
        (close_forall vw th_wvs2_in_vng)
    val th_vngs_eq_ust =
      def_to_intro
        (Weak c_vngs (inst (lo_class eUnionPowVB) (inst (lo_class eStepGf) (Thm.EqDef vX vY))))
        (AndR th_vngs_vng_sub_ust th_vngs_ust_sub_vng)
    val th_von_neumann_step_g_on_stage =
      close_forall_direct vf
        (close_forall_direct vV (close_forall vA th_vngs_eq_ust))
    val fm_vn_full_hyp =
      And (Eq eVA eStepGf) fm_vng_stage_hyp
    val c_vn_full = ctx1 fm_vn_full_hyp
    val th_vnf_id = Ident Fau fm_vn_full_hyp
    val th_vnf_VA_eq_step = and_elim1_I th_vnf_id
    val th_vnf_stage_hyp = and_elim2_I th_vnf_id
    val th_vnf_step_eq_ust =
      MP th_vnf_stage_hyp
         (Weak c_vn_full
           (inst (lo_class ctA)
             (inst (lo_class ctV)
               (inst (lo_class ctf) th_von_neumann_step_g_on_stage))))
    val th_vnf_VA_eq_ust =
      MP (AndR th_vnf_VA_eq_step th_vnf_step_eq_ust)
         (Weak c_vn_full
           (inst (lo_class eUnionPowVB) (inst (lo_class eStepGf) (inst (lo_class eVA) thm_eq_trans))))
    val th_vnf_impl = ImplR (AndR th_vnf_step_eq_ust th_vnf_VA_eq_ust)
    val th_f_base_inst = inst (lo_class ctf) th_von_neumann_step_g_empty
    val th_vn_hierarchy_combined =
      close_forall_direct vf
        (close_forall_direct vV
          (close_forall_direct vA (AndR th_f_base_inst th_vnf_impl)))
in
val thm_von_neumann_step_g_on_stage = th_von_neumann_step_g_on_stage;
val thm_von_neumann_step_g_empty = th_von_neumann_step_g_empty;
val thm_von_neumann_hierarchy_by_recursion = th_vn_hierarchy_combined;
end;

(* [WHY] forall B in A. f(B) = V(B) stated with FamEqOver(f, V, A) *)
val thm_von_neumann_hierarchy_by_recursion =
  Thm.name_theorem "thm_von_neumann_hierarchy_by_transfinite_recursion"
    (let open GlobVar SeqKitBase
         val stage = allE thm_von_neumann_hierarchy_by_recursion
                          [EVar vF, EVar vV, EVar vA]
     in EqSubst.fold_with fold_fam_eq_over (allI vF (allI vV (allI vA stage))) end);  (* #8220: cited by name *)

val () = List.app (verified_twice "a theorem of von_neumann_step.ML is not proved again")
  [thm_von_neumann_step_g_on_stage,
   thm_von_neumann_step_g_empty,
   thm_von_neumann_hierarchy_by_recursion,
   def_von_neumann_step_g_instance];
