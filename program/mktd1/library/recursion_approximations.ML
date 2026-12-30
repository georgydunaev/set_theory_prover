(* Approximations of a recursive function are sets, included in its graph. *)
use "mktd1/library/class_definitions.ML";
use "mktd1/library/power_and_union_members.ML";
use "mktd1/library/domain_restriction.ML";

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_def_approx = EqSubst.expanded_cached def_transfinite_approx_cert [vG, vg]
    val th_def_trec = Thm.PedestalDef def_transfinite_rec_graph_cert [vG, vg]
in
val def_transfinite_approx_instance = th_def_approx;
val def_transfinite_rec_graph_instance = th_def_trec;
end;

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_def_approx = def_transfinite_approx_instance
    val th_def_trec = def_transfinite_rec_graph_instance
    val th_in_restrict_iff = thm_in_restrict_iff
    (* 4b. Step 2 / Step 3 Concrete Approximation Class & Union Inclusion Lemmas:
           - thm_approx_is_set:
               forall G g, TransfiniteApprox(G, g) -> (g set)
           - thm_in_approx_class_iff:
               forall G g, (g in { h : Class | TransfiniteApprox(G, h) }) <-> TransfiniteApprox(G, g)
           - thm_approx_sub_transfinite_rec:
               forall G g, TransfiniteApprox(G, g) -> (g c= TransfiniteRec(G))
           - thm_restrict_agree_from_sub:
               forall F g B,
                 ((g c= F) /\ (forall z, (((z in F) /\ (pr1(z) in B)) -> (z in g)))) ->
                 (Restrict(F, B) = Restrict(g, B)) *)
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
    val th_approx_is_set =
      close_forall_direct vG (close_forall vg th_g_is_set_from_ap)
    val b_approx_cls = (ClassBound vg (fmTransfiniteApprox (ctG, ctg)))
    val eApproxCls = CKappa (b_approx_cls)
    val fm_g_in_ApproxCls = In ctg eApproxCls
    val c_g_in_AC = ctx1 fm_g_in_ApproxCls
    val th_g_in_AC_iff = ComprIff b_approx_cls
    val th_g_in_AC_to_ap =
      and_elim2_I
        (def_to_elim (Weak c_g_in_AC th_g_in_AC_iff) (Ident Fau fm_g_in_ApproxCls))
    val th_ap_to_g_in_AC =
      def_to_intro
        (Weak c_ap_Gg th_g_in_AC_iff)
        (AndR th_g_is_set_from_ap th_ap_Gg_id)
    val th_in_approx_class_iff =
      close_forall_direct vG
        (close_forall_direct vg
          (DefGen.iff_intro
            (ImplR th_g_in_AC_to_ap) (ImplR th_ap_to_g_in_AC)))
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
    val th_approx_sub_transfinite_rec =
      close_forall_direct vG (close_forall vg th_g_sub_trec_in_ctx)
    (* Concrete Step 3 Restriction Agreement from Subclass & Domain Coverage:
         forall F g B,
           ((g c= F) /\ (forall z, (((z in F) /\ (pr1(z) in B)) -> (z in g)))) ->
           (Restrict(F, B) = Restrict(g, B)) *)
    val eRFB_s3 = eRestrict (ctF, ctB)
    val eRgB_s3 = eRestrict (ctg, ctB)
    val fm_g_sub_F = Sub ctg ctF
    val fm_cov_B =
      Fora (TyVariable_id (vz, TClass))
        (Impl (And (In ctz ctF) (In (ePr1 ctz) ctB)) (In ctz ctg))
    val fm_s3_hyp = And fm_g_sub_F fm_cov_B
    val c_s3 = ctx1 fm_s3_hyp
    val th_s3_id = Ident Fau fm_s3_hyp
    val th_s3_g_sub_F = and_elim1_I th_s3_id
    val th_s3_cov = and_elim2_I th_s3_id
    (* RFB c= RgB *)
    val fm_z_in_RFB = In ctz eRFB_s3
    val c_zRFB_s3 = Ctx_EQuote (XCtx_of_formulas [fm_z_in_RFB, fm_s3_hyp])
    val th_zrf_in = InCtx c_s3 (Ident Fau fm_z_in_RFB)
    val th_zrf_unf =
      def_to_elim
        (Weak c_zRFB_s3
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctF) th_in_restrict_iff))))
        th_zrf_in
    val th_zrf_pr1 = and_elim2_I th_zrf_unf
    val th_zrf_cov = Weak (ctx1 fm_z_in_RFB) th_s3_cov
    val th_zrf_in_g = MP th_zrf_unf (inst (lo_class ctz) th_zrf_cov)
    val th_zrf_in_RgB =
      def_to_intro
        (Weak c_zRFB_s3
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctg) th_in_restrict_iff))))
        (AndR th_zrf_in_g th_zrf_pr1)
    val th_s3_RFB_sub_RgB =
      def_to_intro
        (Weak c_s3 (inst (lo_class eRgB_s3) (inst (lo_class eRFB_s3) (Thm.SubDef vX vY vz))))
        (close_forall vz th_zrf_in_RgB)
    (* RgB c= RFB *)
    val fm_z_in_RgB = In ctz eRgB_s3
    val c_zRgB_s3 = Ctx_EQuote (XCtx_of_formulas [fm_z_in_RgB, fm_s3_hyp])
    val th_zrg_in = InCtx c_s3 (Ident Fau fm_z_in_RgB)
    val th_zrg_unf =
      def_to_elim
        (Weak c_zRgB_s3
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctg) th_in_restrict_iff))))
        th_zrg_in
    val th_zrg_in_g = and_elim1_I th_zrg_unf
    val th_zrg_pr1 = and_elim2_I th_zrg_unf
    val th_zrg_gsubF_unf =
      def_to_elim
        (Weak c_zRgB_s3 (inst (lo_class ctF) (inst (lo_class ctg) (Thm.SubDef vX vY va))))
        (Weak (ctx1 fm_z_in_RgB) th_s3_g_sub_F)
    val th_zrg_in_F = MP th_zrg_in_g (inst (lo_class ctz) th_zrg_gsubF_unf)
    val th_zrg_in_RFB =
      def_to_intro
        (Weak c_zRgB_s3
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctF) th_in_restrict_iff))))
        (AndR th_zrg_in_F th_zrg_pr1)
    val th_s3_RgB_sub_RFB =
      def_to_intro
        (Weak c_s3 (inst (lo_class eRFB_s3) (inst (lo_class eRgB_s3) (Thm.SubDef vX vY vz))))
        (close_forall vz th_zrg_in_RFB)
    val th_s3_RFB_eq_RgB =
      def_to_intro
        (Weak c_s3 (inst (lo_class eRgB_s3) (inst (lo_class eRFB_s3) (Thm.EqDef vX vY))))
        (AndR th_s3_RFB_sub_RgB th_s3_RgB_sub_RFB)
    val th_restrict_agree_from_sub =
      close_forall_direct vF
        (close_forall_direct vg (close_forall vB th_s3_RFB_eq_RgB))
in
val thm_approx_is_set = th_approx_is_set;
val thm_in_approx_class_iff = th_in_approx_class_iff;
val thm_approx_sub_transfinite_rec = th_approx_sub_transfinite_rec;
val thm_restrict_agree_from_sub = th_restrict_agree_from_sub;
end;

val () = List.app (verified_twice "a theorem of recursion_approximations.ML is not proved again")
  [thm_approx_is_set,
   thm_in_approx_class_iff,
   thm_approx_sub_transfinite_rec,
   thm_restrict_agree_from_sub,
   def_transfinite_approx_instance,
   def_transfinite_rec_graph_instance];
