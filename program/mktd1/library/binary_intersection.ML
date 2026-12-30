(* Members of an intersection; an intersection of transitive classes is transitive. *)
use "mktd1/library/members_are_sets.ML";

local
    open GlobVar
    open DefGen.SequentSteps
    (* ---------------------------------------------------------------------- *)
    (* 3. Binary Intersection & Step 0a:                                      *)
    (*    ((A transitive /\ B transitive) -> ((A n B) transitive)),           *)
    (*    ((U transitive) -> ((U n ON) ordinal)),                             *)
    (*    ((U class-universe) -> ((U n ON) ordinal))                                *)
    (* ---------------------------------------------------------------------- *)
    val eAB_inter = EInject (CHBinInter (ctA, ctB))
    val fm_w_in_A = In ctw ctA
    val fm_w_in_B = In ctw ctB
    val fm_w_in_AB_conj = And fm_w_in_A fm_w_in_B
    val b_inter = (ClassBound vw fm_w_in_AB_conj)
    val kappa_inter = CKappa (b_inter)
    val th_binter_def =
      inst (lo_class ctB) (inst (lo_class ctA) (Thm.BinInterDef vA vB vw))
    val th_lis_inter =
      inst (lo_class kappa_inter)
        (inst (lo_class eAB_inter) (LeftInSound vX vY vz))
    val th_forall_z_inter_iff = MP th_binter_def th_lis_inter
    val th_w_in_inter_iff_kappa = inst (lo_class ctw) th_forall_z_inter_iff
    val th_w_in_kappa_inter_iff = ComprIff b_inter
    val fm_w_in_inter = In ctw eAB_inter
    val c_w_in_inter = ctx1 fm_w_in_inter
    val c_w_in_AB_conj = ctx1 fm_w_in_AB_conj
    val int_s1 = def_to_elim (Weak c_w_in_inter th_w_in_inter_iff_kappa) (Ident Fau fm_w_in_inter)
    val int_s2 = def_to_elim (Weak c_w_in_inter th_w_in_kappa_inter_iff) int_s1
    val th_ctx_in_inter_to_conj = and_elim2_I int_s2
    val th_conj_id = Ident Fau fm_w_in_AB_conj
    val th_conj_w_set = in_to_set ctw ctA (and_elim1_I th_conj_id)
    val int_s3 =
      def_to_intro
        (Weak c_w_in_AB_conj th_w_in_kappa_inter_iff)
        (AndR th_conj_w_set th_conj_id)
    val th_ctx_conj_to_in_inter =
      def_to_intro (Weak c_w_in_AB_conj th_w_in_inter_iff_kappa) int_s3
    val th_w_in_inter_iff =
      DefGen.iff_intro
        (ImplR th_ctx_in_inter_to_conj)
        (ImplR th_ctx_conj_to_in_inter)
    val th_fa_in_bininter_iff =
      close_forall_direct vA (close_forall_direct vB (close_forall_direct vw th_w_in_inter_iff))
    fun bininter_iff_at (tA: Class.Expression) (tB: Class.Expression) (tx: Class.Expression) : Thm =
      inst (lo_class tx) (inst (lo_class tB) (inst (lo_class tA) th_fa_in_bininter_iff))
    val fm_x_in_B = In ctx ctB
    val fm_x_in_inter = In ctx eAB_inter
    val fm_A_tr = EInject (HPTrans ctA)
    val fm_B_tr = EInject (HPTrans ctB)
    val fm_AB_tr = And fm_A_tr fm_B_tr
    val fm_a_in_x = In cta ctx
    val c_tr3 = Ctx_EQuote (XCtx_of_formulas [fm_a_in_x, fm_x_in_inter, fm_AB_tr])
    val th_tr3_a_in_x = InCtx (Ctx_EQuote (XCtx_of_formulas [fm_x_in_inter, fm_AB_tr])) (Ident Fau fm_a_in_x)
    val th_tr3_x_in_inter =
      Weak (ctx1 fm_a_in_x) (InCtx (ctx1 fm_AB_tr) (Ident Fau fm_x_in_inter))
    val th_tr3_AB_tr =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_a_in_x, fm_x_in_inter])) (Ident Fau fm_AB_tr)
    val th_tr3_A_tr = and_elim1_I th_tr3_AB_tr
    val th_tr3_B_tr = and_elim2_I th_tr3_AB_tr
    val th_tr3_x_in_A_and_B =
      def_to_elim (Weak c_tr3 (bininter_iff_at ctA ctB ctx)) th_tr3_x_in_inter
    val th_tr3_x_in_A = and_elim1_I th_tr3_x_in_A_and_B
    val th_tr3_x_in_B = and_elim2_I th_tr3_x_in_A_and_B
    val th_tr3_A_tr_unf =
      def_to_elim (Weak c_tr3 (inst (lo_class ctA) (Thm.TransDef vA vX))) th_tr3_A_tr
    val th_tr3_x_sub_A = MP th_tr3_x_in_A (inst (lo_class ctx) th_tr3_A_tr_unf)
    val th_tr3_x_sub_A_unf =
      def_to_elim
        (Weak c_tr3 (inst (lo_class ctA) (inst (lo_class ctx) (Thm.SubDef vX vY va))))
        th_tr3_x_sub_A
    val th_tr3_a_in_A = MP th_tr3_a_in_x (inst (lo_class cta) th_tr3_x_sub_A_unf)
    val th_tr3_B_tr_unf =
      def_to_elim (Weak c_tr3 (inst (lo_class ctB) (Thm.TransDef vA vX))) th_tr3_B_tr
    val th_tr3_x_sub_B = MP th_tr3_x_in_B (inst (lo_class ctx) th_tr3_B_tr_unf)
    val th_tr3_x_sub_B_unf =
      def_to_elim
        (Weak c_tr3 (inst (lo_class ctB) (inst (lo_class ctx) (Thm.SubDef vX vY va))))
        th_tr3_x_sub_B
    val th_tr3_a_in_B = MP th_tr3_a_in_x (inst (lo_class cta) th_tr3_x_sub_B_unf)
    val th_tr3_a_in_inter =
      def_to_intro
        (Weak c_tr3 (bininter_iff_at ctA ctB cta))
        (AndR th_tr3_a_in_A th_tr3_a_in_B)
    val th_tr2_fa_a = close_forall va th_tr3_a_in_inter
    val c_tr2 = Ctx_EQuote (XCtx_of_formulas [fm_x_in_inter, fm_AB_tr])
    val th_tr2_x_sub_inter =
      def_to_intro
        (Weak c_tr2 (inst (lo_class eAB_inter) (inst (lo_class ctx) (Thm.SubDef vX vY va))))
        th_tr2_fa_a
    val th_tr1_fa_x = close_forall vx th_tr2_x_sub_inter
    val th_tr1_inter_tr =
      def_to_intro
        (Weak (ctx1 fm_AB_tr) (inst (lo_class eAB_inter) (Thm.TransDef vA vx)))
        th_tr1_fa_x
    val th_fa_bininter_transitive =
      close_forall_direct vA (close_forall vB th_tr1_inter_tr)
in
val thm_in_bininter_iff = th_fa_in_bininter_iff;
val thm_bininter_transitive = th_fa_bininter_transitive;
end;

val thm_in_bininter_iff = DefGen.verify "lem_member_of_intersection" thm_in_bininter_iff;

val () = List.app (fn (name, th) => DefGen.cite_as name th)
  [("thm_in_bininter_iff", thm_in_bininter_iff)];
