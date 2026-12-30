(* Classes closed under indexed unions; from them, closed under unions. *)
use "mktd1/library/class_equality.ML";
use "mktd1/library/members_are_sets.ML";
use "mktd1/library/power_and_union_members.ML";

val def_indexed_union_closed_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_indexed_union_closed",
      params = [vU],
      extra_bound = [vD, vF],
      lhs = fn [U] =>
              EInject (HP (TpSymbol ("isIndexedUnionClosed", false, [EInject (HLO (VClass U))])))
             | _ => raise (excErr "def_indexed_union_closed: arity mismatch"),
      rhs = fn [U] => (fn [I_var, f_var] =>
        let
          val eI = EVar I_var
          val ef = EVar f_var
          val eDomf = EInject (CHDom ef)
          val eImg = EInject (CHImage (ef, eI))
          val fm_hyp =
            And (In eI U)
                (And (EInject (HPClassFunc ef))
                     (And (Sub eI eDomf)
                          (Sub eImg U)))
        in
          Fora (TyVariable_id (I_var, TClass))
            (Fora (TyVariable_id (f_var, TClass))
              (Impl fm_hyp (In (EInject (CHUnion eImg)) U)))
        end
       | _ => raise (excErr "def_indexed_union_closed: extra_bound mismatch"))
       | _ => raise (excErr "def_indexed_union_closed: params mismatch")
    }
  end;

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    (* 0. Definition theorems *)
    val th_def_iuc = Thm.PedestalDef def_indexed_union_closed_cert [vU, vD, vf]
in
val def_indexed_union_closed_instance = th_def_iuc;
end;

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_def_iuc = def_indexed_union_closed_instance
    val th_eq_sym = thm_eq_sym
    val th_eq_trans = thm_eq_trans
    val th_in_uunion_iff = thm_in_unary_union_iff
    (* 5. Step 1a Part 1: Identity function image equals index set I:
          forall f I, (forall a, ((a in I) -> (f(a) = a))) -> (f[I] = I) *)
    val eImg_fI = EInject (CHImage (ctf, ctD))
    val fm_a_in_I = In cta ctD
    val fm_fa_eq_a = Eq (EInject (CHValOf (ctf, cta))) cta
    val fm_id_on_I = Fora (TyVariable_id (va, TClass)) (Impl fm_a_in_I fm_fa_eq_a)
    val c_id_on_I = ctx1 fm_id_on_I
    val fm_fa_eq_b = Eq (EInject (CHValOf (ctf, cta))) ctb
    val fm_ex_a_img = Exis (TyVariable_id (va, TClass)) (And fm_a_in_I fm_fa_eq_b)
    val b_img = (ClassBound vb fm_ex_a_img)
    val kappa_img = CKappa (b_img)
    val th_img_def =
      inst (lo_class ctD)
        (inst (lo_class ctf) (Thm.PedestalDef def_relational_image_cert [vf, vA, vb, va]))
    val th_lis_img =
      inst (lo_class kappa_img)
        (inst (lo_class eImg_fI) (LeftInSound vX vY vz))
    val th_b_in_img_iff_kappa = inst (lo_class ctb) (MP th_img_def th_lis_img)
    val th_b_in_kappa_img_iff = ComprIff b_img
    (* Direction 1: [b in f[I], fm_id_on_I] |- b in I *)
    val fm_aI_and_fab = And fm_a_in_I fm_fa_eq_b
    val c_af_id = Ctx_EQuote (XCtx_of_formulas [fm_aI_and_fab, fm_id_on_I])
    val th_af_id_hyp = InCtx c_id_on_I (Ident Fau fm_aI_and_fab)
    val th_af_a_in_I = and_elim1_I th_af_id_hyp
    val th_af_fa_eq_b = and_elim2_I th_af_id_hyp
    val th_af_id_law = Weak (ctx1 fm_aI_and_fab) (Ident Fau fm_id_on_I)
    val th_af_fa_eq_a = MP th_af_a_in_I (inst (lo_class cta) th_af_id_law)
    val th_af_a_eq_fa =
      MP th_af_fa_eq_a
         (Weak c_af_id
           (inst (lo_class cta)
             (inst (lo_class (EInject (CHValOf (ctf, cta)))) th_eq_sym)))
    val th_af_a_eq_b =
      MP (AndR th_af_a_eq_fa th_af_fa_eq_b)
         (Weak c_af_id
           (inst (lo_class ctb)
             (inst (lo_class (EInject (CHValOf (ctf, cta))))
               (inst (lo_class cta) th_eq_trans))))
    val th_ris_ab =
      inst (lo_class ctb) (inst (lo_class cta) (RightInSound vX vY vW))
    val th_af_forall_W = MP th_af_a_eq_b (Weak c_af_id th_ris_ab)
    val th_af_b_in_I = def_to_elim (inst (lo_class ctD) th_af_forall_W) th_af_a_in_I
    val th_ex_a_to_b_in_I =
      ImplR (ExisL (Fm_EQuote fm_aI_and_fab) va va TClass th_af_b_in_I)
    val fm_b_in_img = In ctb eImg_fI
    val c_bimg_id = Ctx_EQuote (XCtx_of_formulas [fm_b_in_img, fm_id_on_I])
    val th_bi_in_img = InCtx c_id_on_I (Ident Fau fm_b_in_img)
    val th_bi_ex_a =
      and_elim2_I
        (def_to_elim
          (Weak c_bimg_id th_b_in_kappa_img_iff)
          (def_to_elim (Weak c_bimg_id th_b_in_img_iff_kappa) th_bi_in_img))
    val th_bi_in_I =
      MP th_bi_ex_a (Weak (ctx1 fm_b_in_img) th_ex_a_to_b_in_I)
    val th_id_img_sub_I =
      def_to_intro
        (Weak c_id_on_I (inst (lo_class ctD) (inst (lo_class eImg_fI) (Thm.SubDef vX vY vb))))
        (close_forall vb th_bi_in_I)
    (* Direction 2: [b in I, fm_id_on_I] |- b in f[I] *)
    val fm_b_in_I = In ctb ctD
    val c_bI_id = Ctx_EQuote (XCtx_of_formulas [fm_b_in_I, fm_id_on_I])
    val th_bI_in_I = InCtx c_id_on_I (Ident Fau fm_b_in_I)
    val th_bI_b_set = in_to_set ctb ctD th_bI_in_I
    val th_bI_id_law = Weak (ctx1 fm_b_in_I) (Ident Fau fm_id_on_I)
    val th_bI_fb_eq_b = MP th_bI_in_I (inst (lo_class ctb) th_bI_id_law)
    val th_bI_ex_a =
      ExisR (Fm_EQuote fm_aI_and_fab) (lo_class ctb) va (AndR th_bI_in_I th_bI_fb_eq_b)
    val th_bI_in_img =
      def_to_intro
        (Weak c_bI_id th_b_in_img_iff_kappa)
        (def_to_intro (Weak c_bI_id th_b_in_kappa_img_iff) (AndR th_bI_b_set th_bI_ex_a))
    val th_id_I_sub_img =
      def_to_intro
        (Weak c_id_on_I (inst (lo_class eImg_fI) (inst (lo_class ctD) (Thm.SubDef vX vY vb))))
        (close_forall vb th_bI_in_img)
    val th_id_img_eq_I =
      def_to_intro
        (Weak c_id_on_I (inst (lo_class ctD) (inst (lo_class eImg_fI) (Thm.EqDef vA vB))))
        (AndR th_id_img_sub_I th_id_I_sub_img)
    val th_step1a_id_fn =
      close_forall_direct vf (close_forall vD th_id_img_eq_I)
    (* 6. Step 1a Part 2: From isIndexedUnionClosed(U), U transitive, and identity witness f,
          derive unary union closure: forall x, (x in U -> U(x) in U) *)
    val fm_U_tr = EInject (HPTrans ctU)
    val fm_iuc_U = EInject (HP (TpSymbol ("isIndexedUnionClosed", false, [lo_class ctU])))
    val fm_f_cf = EInject (HPClassFunc ctf)
    val fm_V_sub_Domf = Sub (EInject (CHSets)) (EInject (CHDom ctf))
    val fm_f_id_all = Fora (TyVariable_id (va, TClass)) (Impl (In cta eSets) fm_fa_eq_a)
    val fm_id_witness = And fm_f_cf (And fm_V_sub_Domf fm_f_id_all)
    val fm_step1a_hyp = And (And fm_U_tr fm_iuc_U) fm_id_witness
    val fm_x_in_U = In ctx ctU
    val c_x_s1a = Ctx_EQuote (XCtx_of_formulas [fm_x_in_U, fm_step1a_hyp])
    val th_s1a_x_in_U = InCtx (ctx1 fm_step1a_hyp) (Ident Fau fm_x_in_U)
    val th_s1a_hyp = Weak (ctx1 fm_x_in_U) (Ident Fau fm_step1a_hyp)
    val th_s1a_tr_iuc = and_elim1_I th_s1a_hyp
    val th_s1a_U_tr = and_elim1_I th_s1a_tr_iuc
    val th_s1a_iuc = and_elim2_I th_s1a_tr_iuc
    val th_s1a_idw = and_elim2_I th_s1a_hyp
    val th_s1a_f_cf = and_elim1_I th_s1a_idw
    val th_s1a_dom_and_id = and_elim2_I th_s1a_idw
    val th_s1a_V_sub_Domf = and_elim1_I th_s1a_dom_and_id
    val th_s1a_f_id_all = and_elim2_I th_s1a_dom_and_id
    (* Show x c= V: for any a in x, a set, hence a in V *)
    val b_top = (ClassBound va Top)
    val kappa_top = CKappa (b_top)
    val th_univ_def = Thm.UnivClassDef va
    val th_lis_univ =
      inst (lo_class kappa_top)
        (inst (lo_class (EInject (CHSets))) (LeftInSound vX vY vz))
    val th_a_in_V_iff_kappa = inst (lo_class cta) (MP th_univ_def th_lis_univ)
    val th_a_in_kappa_top_iff = ComprIff b_top
    val fm_a_in_x = In cta ctx
    val c_ax = ctx1 fm_a_in_x
    val th_ax_set = in_to_set cta ctx (Ident Fau fm_a_in_x)
    val th_ax_in_V =
      def_to_intro
        (Weak c_ax th_a_in_V_iff_kappa)
        (def_to_intro (Weak c_ax th_a_in_kappa_top_iff) (AndR th_ax_set (A13 c_ax)))
    (* By transitivity of Sub (x c= V and V c= Dom(f)), get x c= Dom(f) *)
    val eDomf = EInject (CHDom ctf)
    val c_ax_s1a = Ctx_EQuote (XCtx_of_formulas [fm_a_in_x, fm_x_in_U, fm_step1a_hyp])
    val th_axs_in_V = InCtx c_x_s1a th_ax_in_V
    val th_axs_V_sub_Domf_unf =
      def_to_elim
        (Weak c_ax_s1a (inst (lo_class eDomf) (inst (lo_class (EInject (CHSets))) (Thm.SubDef vX vY va))))
        (Weak (ctx1 fm_a_in_x) th_s1a_V_sub_Domf)
    val th_axs_in_Domf = MP th_axs_in_V (inst (lo_class cta) th_axs_V_sub_Domf_unf)
    val th_s1a_x_sub_Domf =
      def_to_intro
        (Weak c_x_s1a (inst (lo_class eDomf) (inst (lo_class ctx) (Thm.SubDef vX vY va))))
        (close_forall va th_axs_in_Domf)
    (* Show forall a, (a in x -> f(a) = a), hence f[x] = x *)
    val th_axs_fa_eq_a =
      MP th_axs_in_V (Weak (ctx1 fm_a_in_x) (inst (lo_class cta) th_s1a_f_id_all))
    val th_s1a_id_on_x = close_forall va th_axs_fa_eq_a
    val th_s1a_fx_eq_x =
      MP th_s1a_id_on_x
         (Weak c_x_s1a (inst (lo_class ctx) (inst (lo_class ctf) th_step1a_id_fn)))
    (* Since U is transitive and x in U, x c= U; since f[x] = x, f[x] c= U *)
    val eImg_fx = EInject (CHImage (ctf, ctx))
    val th_s1a_U_tr_unf =
      def_to_elim (Weak c_x_s1a (inst (lo_class ctU) (Thm.TransDef vA vB))) th_s1a_U_tr
    val th_s1a_x_sub_U = MP th_s1a_x_in_U (inst (lo_class ctx) th_s1a_U_tr_unf)
    val th_s1a_fx_sub_x =
      and_elim1_I
        (def_to_elim
          (Weak c_x_s1a (inst (lo_class ctx) (inst (lo_class eImg_fx) (Thm.EqDef vA vB))))
          th_s1a_fx_eq_x)
    val fm_a_in_fx = In cta eImg_fx
    val c_afx_s1a = Ctx_EQuote (XCtx_of_formulas [fm_a_in_fx, fm_x_in_U, fm_step1a_hyp])
    val th_afx_in_fx = InCtx c_x_s1a (Ident Fau fm_a_in_fx)
    val th_afx_fx_sub_x_unf =
      def_to_elim
        (Weak c_afx_s1a (inst (lo_class ctx) (inst (lo_class eImg_fx) (Thm.SubDef vX vY va))))
        (Weak (ctx1 fm_a_in_fx) th_s1a_fx_sub_x)
    val th_afx_in_x = MP th_afx_in_fx (inst (lo_class cta) th_afx_fx_sub_x_unf)
    val th_afx_x_sub_U_unf =
      def_to_elim
        (Weak c_afx_s1a (inst (lo_class ctU) (inst (lo_class ctx) (Thm.SubDef vX vY va))))
        (Weak (ctx1 fm_a_in_fx) th_s1a_x_sub_U)
    val th_afx_in_U = MP th_afx_in_x (inst (lo_class cta) th_afx_x_sub_U_unf)
    val th_s1a_fx_sub_U =
      def_to_intro
        (Weak c_x_s1a (inst (lo_class ctU) (inst (lo_class eImg_fx) (Thm.SubDef vX vY va))))
        (close_forall va th_afx_in_U)
    (* Apply isIndexedUnionClosed(U) at I := x, f := f to get U(f[x]) in U *)
    val th_s1a_iuc_unf =
      def_to_elim
        (Weak c_x_s1a (inst (lo_class ctU) th_def_iuc))
        th_s1a_iuc
    val th_s1a_iuc_at_xf =
      inst (lo_class ctf) (inst (lo_class ctx) th_s1a_iuc_unf)
    val th_s1a_iuc_conj =
      AndR th_s1a_x_in_U
           (AndR th_s1a_f_cf
                 (AndR th_s1a_x_sub_Domf th_s1a_fx_sub_U))
    val th_s1a_ufx_in_U = MP th_s1a_iuc_conj th_s1a_iuc_at_xf
    (* Show U(f[x]) = U(x) and transport U(f[x]) in U to U(x) in U *)
    val eUnion_fx = EInject (CHUnion eImg_fx)
    val eUnion_x = EInject (CHUnion ctx)
    val th_lis_fx_x =
      inst (lo_class ctx) (inst (lo_class eImg_fx) (LeftInSound vX vY vz))
    val th_s1a_fa_z_fx_x = MP th_s1a_fx_eq_x (Weak c_x_s1a th_lis_fx_x)
    (* U(f[x]) c= U(x) *)
    val fm_w_in_ufx = In ctw eUnion_fx
    val c_wufx = Ctx_EQuote (XCtx_of_formulas [fm_w_in_ufx, fm_x_in_U, fm_step1a_hyp])
    val th_wu1_in = InCtx c_x_s1a (Ident Fau fm_w_in_ufx)
    val th_wu1_set_ex =
      def_to_elim
        (Weak c_wufx (inst (lo_class ctw) (inst (lo_class eImg_fx) th_in_uunion_iff)))
        th_wu1_in
    val th_wu1_w_set = and_elim1_I th_wu1_set_ex
    val th_wu1_ex_y = and_elim2_I th_wu1_set_ex
    val th_s1a_y_in_fx_iff_x = inst (lo_class cty) th_s1a_fa_z_fx_x
    val fm_y_in_fx_and_wy = And (In cty eImg_fx) (In ctw cty)
    val th_yfx_id = InCtx c_wufx (Ident Fau fm_y_in_fx_and_wy)
    val th_yfx_in_fx = and_elim1_I th_yfx_id
    val th_yfx_w_in_y = and_elim2_I th_yfx_id
    val th_yfx_in_x =
      def_to_elim
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_y_in_fx_and_wy, fm_w_in_ufx])) th_s1a_y_in_fx_iff_x)
        th_yfx_in_fx
    val th_yfx_ex_y_x =
      ExisR (Fm_EQuote (And (In cty ctx) (In ctw cty))) (lo_class cty) vy
        (AndR th_yfx_in_x th_yfx_w_in_y)
    val th_wu1_ex_y_x =
      MP th_wu1_ex_y
         (ImplR (ExisL (Fm_EQuote fm_y_in_fx_and_wy) vy vy TClass th_yfx_ex_y_x))
    val th_wu1_in_ux =
      def_to_intro
        (Weak c_wufx (inst (lo_class ctw) (inst (lo_class ctx) th_in_uunion_iff)))
        (AndR th_wu1_w_set th_wu1_ex_y_x)
    val th_s1a_ufx_sub_ux =
      def_to_intro
        (Weak c_x_s1a (inst (lo_class eUnion_x) (inst (lo_class eUnion_fx) (Thm.SubDef vX vY vw))))
        (close_forall vw th_wu1_in_ux)
    (* U(x) c= U(f[x]) *)
    val fm_w_in_ux = In ctw eUnion_x
    val c_wux = Ctx_EQuote (XCtx_of_formulas [fm_w_in_ux, fm_x_in_U, fm_step1a_hyp])
    val th_wu2_in = InCtx c_x_s1a (Ident Fau fm_w_in_ux)
    val th_wu2_set_ex =
      def_to_elim
        (Weak c_wux (inst (lo_class ctw) (inst (lo_class ctx) th_in_uunion_iff)))
        th_wu2_in
    val th_wu2_w_set = and_elim1_I th_wu2_set_ex
    val th_wu2_ex_y = and_elim2_I th_wu2_set_ex
    val fm_y_in_x_and_wy = And (In cty ctx) (In ctw cty)
    val th_yx_id = InCtx c_wux (Ident Fau fm_y_in_x_and_wy)
    val th_yx_in_x = and_elim1_I th_yx_id
    val th_yx_w_in_y = and_elim2_I th_yx_id
    val th_yx_in_fx =
      def_to_intro
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_y_in_x_and_wy, fm_w_in_ux])) th_s1a_y_in_fx_iff_x)
        th_yx_in_x
    val th_yx_ex_y_fx =
      ExisR (Fm_EQuote fm_y_in_fx_and_wy) (lo_class cty) vy
        (AndR th_yx_in_fx th_yx_w_in_y)
    val th_wu2_ex_y_fx =
      MP th_wu2_ex_y
         (ImplR (ExisL (Fm_EQuote fm_y_in_x_and_wy) vy vy TClass th_yx_ex_y_fx))
    val th_wu2_in_ufx =
      def_to_intro
        (Weak c_wux (inst (lo_class ctw) (inst (lo_class eImg_fx) th_in_uunion_iff)))
        (AndR th_wu2_w_set th_wu2_ex_y_fx)
    val th_s1a_ux_sub_ufx =
      def_to_intro
        (Weak c_x_s1a (inst (lo_class eUnion_fx) (inst (lo_class eUnion_x) (Thm.SubDef vX vY vw))))
        (close_forall vw th_wu2_in_ufx)
    val th_s1a_ufx_eq_ux_fixed =
      def_to_intro
        (Weak c_x_s1a (inst (lo_class eUnion_x) (inst (lo_class eUnion_fx) (Thm.EqDef vA vB))))
        (AndR th_s1a_ufx_sub_ux th_s1a_ux_sub_ufx)
    val th_ris_ufx_ux =
      inst (lo_class eUnion_x) (inst (lo_class eUnion_fx) (RightInSound vX vY vW))
    val th_s1a_forall_W = MP th_s1a_ufx_eq_ux_fixed (Weak c_x_s1a th_ris_ufx_ux)
    val th_s1a_ux_in_U =
      def_to_elim (inst (lo_class ctU) th_s1a_forall_W) th_s1a_ufx_in_U
    val th_s1a_fa_x = close_forall vx th_s1a_ux_in_U
    val th_step1a_uc_from_iuc =
      close_forall_direct vU (close_forall vf th_s1a_fa_x)
in
val thm_step1a_id_image_eq = th_step1a_id_fn;
val thm_step1a_union_closed_from_indexed_union = th_step1a_uc_from_iuc;
end;

val thm_step1a_union_closed_from_indexed_union = DefGen.verify "lem_union_closed_from_identity_witness" thm_step1a_union_closed_from_indexed_union;  (* #8220: cited by name *)
