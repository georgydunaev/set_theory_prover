(* U n ON is a limit ordinal for each universe U. *)
use "mktd1/library/universe_projections.ML";
use "mktd1/library/limit_ordinals.ML";
use "mktd1/library/empty_set.ML";
use "mktd1/library/class_of_ordinals.ML";
use "mktd1/library/binary_intersection.ML";
use "mktd1/library/ordinal_successor.ML";

local
    open GlobVar
    open DefGen.SequentSteps
    val th_emp_ord = thm_emptyset_is_ordinal
    val th_fa_bininter_transitive = thm_bininter_transitive
    val th_fa_emp_sub_X = thm_emptyset_subclass_all
    val th_fa_in_bininter_iff = thm_in_bininter_iff
    val th_fa_in_on_to_ord = thm_in_on_to_ordinal
    val th_fa_set_ord_to_in_on = thm_set_ord_to_in_on
    val th_fa_sub_emp_to_eq = thm_subclass_emptyset_to_eq_emptyset
    val th_on_trans = thm_on_is_transitive
    val b_bot = (ClassBound vx Bot)
    val kappa_bot = CKappa (b_bot)
    val th_emp_def = Thm.EmptySetDef vx
    val th_lis_emp =
      inst (lo_class kappa_bot)
        (inst (lo_class eEmptySet) (LeftInSound vX vY vz))
    val th_forall_z_emp_iff = MP th_emp_def th_lis_emp
    val th_x_in_emp_iff_kappa = inst (lo_class ctx) th_forall_z_emp_iff
    val th_x_in_kappa_bot_iff = ComprIff b_bot
    val fm_x_in_emp = In ctx eEmptySet
    val c_x_in_emp = ctx1 fm_x_in_emp
    val emp_s1 = def_to_elim (Weak c_x_in_emp th_x_in_emp_iff_kappa) (Ident Fau fm_x_in_emp)
    val emp_s2 = def_to_elim (Weak c_x_in_emp th_x_in_kappa_bot_iff) emp_s1
    val th_ctx_in_emp_to_bot = and_elim2_I emp_s2
    val th_fa_in_emp_to_bot = close_forall vx th_ctx_in_emp_to_bot
    fun ex_falso_from_in_emptyset (t: Class.Expression) (th_in_emp: Thm) (target_fm: Truth.Expression) : Thm =
      let
        val c = ctx_of th_in_emp
        val th_to_bot = Weak c (inst (lo_class t) th_fa_in_emp_to_bot)
        val th_bot = MP th_in_emp th_to_bot
      in
        MP th_bot (A11 c target_fm)
      end
    val eOn = EInject (CHOn)
    fun bininter_iff_at (tA: Class.Expression) (tB: Class.Expression) (tx: Class.Expression) : Thm =
      inst (lo_class tx) (inst (lo_class tB) (inst (lo_class tA) th_fa_in_bininter_iff))
    val fm_a_in_x = In cta ctx
    (* Step 0a: forall (U:Class), ((U transitive) -> ((U n ON) ordinal)) *)
    val eKappa = EInject (CHBinInter (ctU, eOn))
    val fm_U_tr = EInject (HPTrans ctU)
    val c_U_tr = ctx1 fm_U_tr
    val th_U_and_On_tr = AndR (Ident Fau fm_U_tr) (Weak c_U_tr th_on_trans)
    val th_kappa_tr =
      MP th_U_and_On_tr
         (Weak c_U_tr (inst (lo_class eOn) (inst (lo_class ctU) th_fa_bininter_transitive)))
    val fm_B_in_kappa = In ctB eKappa
    val c_B_kappa = Ctx_EQuote (XCtx_of_formulas [fm_B_in_kappa, fm_U_tr])
    val th_Bk_in_kappa = InCtx c_U_tr (Ident Fau fm_B_in_kappa)
    val th_Bk_in_On =
      and_elim2_I (def_to_elim (Weak c_B_kappa (bininter_iff_at ctU eOn ctB)) th_Bk_in_kappa)
    val th_Bk_ord =
      MP th_Bk_in_On (Weak c_B_kappa (inst (lo_class ctB) th_fa_in_on_to_ord))
    val th_Bk_tr =
      and_elim1_I
        (def_to_elim (Weak c_B_kappa (inst (lo_class ctB) (Thm.OrdDef vA vX))) th_Bk_ord)
    val th_fa_Bk_tr = close_forall vB th_Bk_tr
    val th_ctx_kappa_ord =
      def_to_intro
        (Weak c_U_tr (inst (lo_class eKappa) (Thm.OrdDef vA vB)))
        (AndR th_kappa_tr th_fa_Bk_tr)
    val th_step0_tr_inter_on_ord = close_forall vU th_ctx_kappa_ord
    val fm_U_univ = EInject (HPClassUniverse ctU)
    val th_u_univ_tr = u_universe_ctx_transitive_thm ()
    val th_u_univ_kappa_ord =
      MP th_u_univ_tr (Weak (ctx1 fm_U_univ) (inst (lo_class ctU) th_step0_tr_inter_on_ord))
    val th_step0_univ_inter_on_ord = close_forall vU th_u_univ_kappa_ord
    (* ---------------------------------------------------------------------- *)
    (* 4. Step 0b: Foundation witness (x in U /\ x n U = emptyset) ->         *)
    (*    (x = emptyset /\ emptyset in U), plus unconditional universe form   *)
    (* ---------------------------------------------------------------------- *)
    val e_xU_inter = EInject (CHBinInter (ctx, ctU))
    val fm_x_in_U = In ctx ctU
    val fm_xU_eq_emp = Eq e_xU_inter eEmptySet
    val fm_fnd_hyp = And fm_U_tr (And fm_x_in_U fm_xU_eq_emp)
    val c_fnd = ctx1 fm_fnd_hyp
    val th_fnd_id = Ident Fau fm_fnd_hyp
    val th_fnd_U_tr = and_elim1_I th_fnd_id
    val th_fnd_rest = and_elim2_I th_fnd_id
    val th_fnd_x_in_U = and_elim1_I th_fnd_rest
    val th_fnd_xU_eq_emp = and_elim2_I th_fnd_rest
    val th_fnd_U_tr_unf =
      def_to_elim (Weak c_fnd (inst (lo_class ctU) (Thm.TransDef vA vB))) th_fnd_U_tr
    val th_fnd_x_sub_U = MP th_fnd_x_in_U (inst (lo_class ctx) th_fnd_U_tr_unf)
    val th_fnd_x_sub_U_unf =
      def_to_elim
        (Weak c_fnd (inst (lo_class ctU) (inst (lo_class ctx) (Thm.SubDef vX vY va))))
        th_fnd_x_sub_U
    val c_a_fnd = Ctx_EQuote (XCtx_of_formulas [fm_a_in_x, fm_fnd_hyp])
    val th_af_a_in_x = InCtx c_fnd (Ident Fau fm_a_in_x)
    val th_af_a_in_U =
      MP th_af_a_in_x (Weak (ctx1 fm_a_in_x) (inst (lo_class cta) th_fnd_x_sub_U_unf))
    val th_af_a_in_xU =
      def_to_intro
        (Weak c_a_fnd (bininter_iff_at ctx ctU cta))
        (AndR th_af_a_in_x th_af_a_in_U)
    val th_lis_xU_emp =
      inst (lo_class eEmptySet)
        (inst (lo_class e_xU_inter) (LeftInSound vX vY vz))
    val th_af_forall_z =
      MP (Weak (ctx1 fm_a_in_x) th_fnd_xU_eq_emp) (Weak c_a_fnd th_lis_xU_emp)
    val th_af_a_in_emp =
      def_to_elim (inst (lo_class cta) th_af_forall_z) th_af_a_in_xU
    val th_fnd_fa_a = close_forall va th_af_a_in_emp
    val th_fnd_x_sub_emp =
      def_to_intro
        (Weak c_fnd (inst (lo_class eEmptySet) (inst (lo_class ctx) (Thm.SubDef vX vY va))))
        th_fnd_fa_a
    val th_fnd_x_eq_emp =
      MP th_fnd_x_sub_emp (Weak c_fnd (inst (lo_class ctx) th_fa_sub_emp_to_eq))
    val th_ris_x_emp =
      inst (lo_class eEmptySet)
        (inst (lo_class ctx) (RightInSound vX vY vW))
    val th_fnd_forall_W = MP th_fnd_x_eq_emp (Weak c_fnd th_ris_x_emp)
    val th_fnd_emp_in_U =
      def_to_elim (inst (lo_class ctU) th_fnd_forall_W) th_fnd_x_in_U
    val th_fnd_both = AndR th_fnd_x_eq_emp th_fnd_emp_in_U
    val th_step0_foundation =
      close_forall_direct vU (close_forall vx th_fnd_both)
    (* Unconditional universe form: (U class-universe) -> (emptyset in U /\ emptyset in (U n ON) /\ ~((U n ON) = emptyset)) *)
    val c_U_univ = ctx1 fm_U_univ
    val th_u_omega_in = u_universe_ctx_omega_in_thm ()
    val th_u_hered_unf = u_universe_ctx_hereditary_unfolded_thm ()
    val th_u_hered_at_omega = MP th_u_omega_in (inst (lo_class eOmega) th_u_hered_unf)
    val th_emp_sub_omega = Weak c_U_univ (inst (lo_class eOmega) th_fa_emp_sub_X)
    val th_u_emp_in_U = MP th_emp_sub_omega (inst (lo_class eEmptySet) th_u_hered_at_omega)
    val th_u_emp_set = in_to_set eEmptySet ctU th_u_emp_in_U
    val th_u_emp_in_On =
      MP (AndR th_u_emp_set (Weak c_U_univ th_emp_ord))
         (Weak c_U_univ (inst (lo_class eEmptySet) th_fa_set_ord_to_in_on))
    val th_u_emp_in_kappa =
      def_to_intro
        (Weak c_U_univ (bininter_iff_at ctU eOn eEmptySet))
        (AndR th_u_emp_in_U th_u_emp_in_On)
    val fm_kappa_eq_emp = Eq eKappa eEmptySet
    val c_keq = Ctx_EQuote (XCtx_of_formulas [fm_kappa_eq_emp, fm_U_univ])
    val th_keq_eq = InCtx c_U_univ (Ident Fau fm_kappa_eq_emp)
    val th_lis_kappa_emp =
      inst (lo_class eEmptySet)
        (inst (lo_class eKappa) (LeftInSound vX vY vz))
    val th_keq_forall_z = MP th_keq_eq (Weak c_keq th_lis_kappa_emp)
    val th_keq_emp_in_emp =
      def_to_elim
        (inst (lo_class eEmptySet) th_keq_forall_z)
        (Weak (ctx1 fm_kappa_eq_emp) th_u_emp_in_kappa)
    val th_keq_bot = ex_falso_from_in_emptyset eEmptySet th_keq_emp_in_emp Bot
    val th_u_kappa_neq_emp = NegR th_keq_bot
    val th_step0_univ_emp =
      close_forall vU (AndR th_u_emp_in_U (AndR th_u_emp_in_kappa th_u_kappa_neq_emp))
in
val thm_step0_transitive_inter_on_is_ordinal = th_step0_tr_inter_on_ord;
val thm_step0_universe_inter_on_is_ordinal = th_step0_univ_inter_on_ord;
val thm_step0_foundation_emptyset_in_u = th_step0_foundation;
val thm_step0_universe_emptyset_in_u = th_step0_univ_emp;
end;

local
    open GlobVar
    open DefGen.SequentSteps
    val e_upair_aa = EInject (CHUPair (cta, cta))
    val e_sng_a = EInject (CHSingleton cta)
    val fm_x_eq_a = Eq ctx cta
    val fm_x_eq_a_or = Or fm_x_eq_a fm_x_eq_a
    val b_upair_aa = (ClassBound vx fm_x_eq_a_or)
    val kappa_upair_aa = CKappa (b_upair_aa)
    val b_sng_a = (ClassBound vx fm_x_eq_a)
    val kappa_sng_a = CKappa (b_sng_a)
    val th_upair_aa_def = inst (lo_class cta) (inst (lo_class cta) (Thm.UPairDef va vb vx))
    val th_lis_upair_aa =
      inst (lo_class kappa_upair_aa)
        (inst (lo_class e_upair_aa) (LeftInSound vX vY vz))
    val th_x_in_upair_aa_iff_kappa =
      inst (lo_class ctx) (MP th_upair_aa_def th_lis_upair_aa)
    val th_x_in_kappa_upair_aa_iff = ComprIff b_upair_aa
    val th_sng_a_def = inst (lo_class cta) (Thm.SingletonSetDef va vx)
    val th_lis_sng_a =
      inst (lo_class kappa_sng_a)
        (inst (lo_class e_sng_a) (LeftInSound vX vY vz))
    val th_x_in_sng_a_iff_kappa =
      inst (lo_class ctx) (MP th_sng_a_def th_lis_sng_a)
    val th_x_in_kappa_sng_a_iff = ComprIff b_sng_a
    val fm_x_in_upair_aa = In ctx e_upair_aa
    val fm_x_in_sng_a = In ctx e_sng_a
    val c_in_up = ctx1 fm_x_in_upair_aa
    val c_in_sng = ctx1 fm_x_in_sng_a
    val up_s1 = def_to_elim (Weak c_in_up th_x_in_upair_aa_iff_kappa) (Ident Fau fm_x_in_upair_aa)
    val up_s2 = def_to_elim (Weak c_in_up th_x_in_kappa_upair_aa_iff) up_s1
    val th_up_x_set = and_elim1_I up_s2
    val th_up_or = and_elim2_I up_s2
    val th_or_to_eq = ImplR (OrL (Ident Fau fm_x_eq_a) (Ident Fau fm_x_eq_a))
    val th_up_eq = MP th_up_or (Weak c_in_up th_or_to_eq)
    val up_s3 = def_to_intro (Weak c_in_up th_x_in_kappa_sng_a_iff) (AndR th_up_x_set th_up_eq)
    val th_ctx_up_to_sng = def_to_intro (Weak c_in_up th_x_in_sng_a_iff_kappa) up_s3
    val th_up_sub_sng =
      def_to_intro
        (inst (lo_class e_sng_a) (inst (lo_class e_upair_aa) (Thm.SubDef vX vY vx)))
        (close_forall vx th_ctx_up_to_sng)
    val sng_s1 = def_to_elim (Weak c_in_sng th_x_in_sng_a_iff_kappa) (Ident Fau fm_x_in_sng_a)
    val sng_s2 = def_to_elim (Weak c_in_sng th_x_in_kappa_sng_a_iff) sng_s1
    val th_sng_x_set = and_elim1_I sng_s2
    val th_sng_eq = and_elim2_I sng_s2
    val th_sng_or = Or1R (Fm_EQuote fm_x_eq_a) th_sng_eq
    val sng_s3 = def_to_intro (Weak c_in_sng th_x_in_kappa_upair_aa_iff) (AndR th_sng_x_set th_sng_or)
    val th_ctx_sng_to_up = def_to_intro (Weak c_in_sng th_x_in_upair_aa_iff_kappa) sng_s3
    val th_sng_sub_up =
      def_to_intro
        (inst (lo_class e_upair_aa) (inst (lo_class e_sng_a) (Thm.SubDef vX vY vx)))
        (close_forall vx th_ctx_sng_to_up)
    val th_upair_aa_eq_sng_a =
      def_to_intro
        (inst (lo_class e_sng_a) (inst (lo_class e_upair_aa) (Thm.EqDef vA vB)))
        (AndR th_up_sub_sng th_sng_sub_up)
    (* Step 1b pairing closure: (isPairful(U) /\ (a in U)) -> (({a} in U) /\ ({a, {a}} in U)) *)
    val fm_U_pf = EInject (HPPairful ctU)
    val fm_a_in_U = In cta ctU
    val fm_pf_and_a = And fm_U_pf fm_a_in_U
    val c_pf_a = ctx1 fm_pf_and_a
    val th_pfa_id = Ident Fau fm_pf_and_a
    val th_pfa_pf = and_elim1_I th_pfa_id
    val th_pfa_a_in_U = and_elim2_I th_pfa_id
    val th_pfa_pf_unf =
      def_to_elim (Weak c_pf_a (inst (lo_class ctU) (Thm.PairfulDef vU vA vB))) th_pfa_pf
    val th_pfa_aa_in_U =
      MP (AndR th_pfa_a_in_U th_pfa_a_in_U)
         (inst (lo_class cta) (inst (lo_class cta) th_pfa_pf_unf))
    val th_ris_up_sng =
      inst (lo_class e_sng_a)
        (inst (lo_class e_upair_aa) (RightInSound vX vY vW))
    val th_pfa_forall_W =
      MP (Weak c_pf_a th_upair_aa_eq_sng_a) (Weak c_pf_a th_ris_up_sng)
    val th_pfa_sng_in_U =
      def_to_elim (inst (lo_class ctU) th_pfa_forall_W) th_pfa_aa_in_U
    val th_pfa_step_pair_in_U =
      MP (AndR th_pfa_a_in_U th_pfa_sng_in_U)
         (inst (lo_class e_sng_a) (inst (lo_class cta) th_pfa_pf_unf))
    val th_step1b_pairs =
      close_forall_direct vU (close_forall va (AndR th_pfa_sng_in_U th_pfa_step_pair_in_U))
in
val thm_step1b_singleton_and_step_pair_in_u = th_step1b_pairs;
end;

local
    open GlobVar
    open DefGen.SequentSteps
    val th_fa_in_bininter_iff = thm_in_bininter_iff
    val th_fa_in_on_to_ord = thm_in_on_to_ordinal
    val th_fa_ord_succ_is_ord = thm_ord_succ_is_ordinal
    val th_fa_set_ord_to_in_on = thm_set_ord_to_in_on
    val th_step0_univ_emp = thm_step0_universe_emptyset_in_u
    val th_step0_univ_inter_on_ord = thm_step0_universe_inter_on_is_ordinal
    val th_step1b_pairs = thm_step1b_singleton_and_step_pair_in_u
    val eOn = EInject (CHOn)
    fun bininter_iff_at (tA: Class.Expression) (tB: Class.Expression) (tx: Class.Expression) : Thm =
      inst (lo_class tx) (inst (lo_class tB) (inst (lo_class tA) th_fa_in_bininter_iff))
    val fm_x_in_B = In ctx ctB
    val eKappa = EInject (CHBinInter (ctU, eOn))
    val fm_B_in_kappa = In ctB eKappa
    val fm_U_univ = EInject (HPClassUniverse ctU)
    val e_upair_aa = EInject (CHUPair (cta, cta))
    val e_sng_a = EInject (CHSingleton cta)
    val fm_x_eq_a = Eq ctx cta
    val fm_x_eq_a_or = Or fm_x_eq_a fm_x_eq_a
    val b_upair_aa = (ClassBound vx fm_x_eq_a_or)
    val kappa_upair_aa = CKappa (b_upair_aa)
    val b_sng_a = (ClassBound vx fm_x_eq_a)
    val kappa_sng_a = CKappa (b_sng_a)
    val th_upair_aa_def = inst (lo_class cta) (inst (lo_class cta) (Thm.UPairDef va vb vx))
    val th_lis_upair_aa =
      inst (lo_class kappa_upair_aa)
        (inst (lo_class e_upair_aa) (LeftInSound vX vY vz))
    val th_x_in_upair_aa_iff_kappa =
      inst (lo_class ctx) (MP th_upair_aa_def th_lis_upair_aa)
    val th_x_in_kappa_upair_aa_iff = ComprIff b_upair_aa
    val th_sng_a_def = inst (lo_class cta) (Thm.SingletonSetDef va vx)
    val th_lis_sng_a =
      inst (lo_class kappa_sng_a)
        (inst (lo_class e_sng_a) (LeftInSound vX vY vz))
    val th_x_in_sng_a_iff_kappa =
      inst (lo_class ctx) (MP th_sng_a_def th_lis_sng_a)
    val th_x_in_kappa_sng_a_iff = ComprIff b_sng_a
    val fm_x_in_upair_aa = In ctx e_upair_aa
    val fm_x_in_sng_a = In ctx e_sng_a
    val c_in_up = ctx1 fm_x_in_upair_aa
    val c_in_sng = ctx1 fm_x_in_sng_a
    val up_s1 = def_to_elim (Weak c_in_up th_x_in_upair_aa_iff_kappa) (Ident Fau fm_x_in_upair_aa)
    val up_s2 = def_to_elim (Weak c_in_up th_x_in_kappa_upair_aa_iff) up_s1
    val th_up_x_set = and_elim1_I up_s2
    val th_up_or = and_elim2_I up_s2
    val th_or_to_eq = ImplR (OrL (Ident Fau fm_x_eq_a) (Ident Fau fm_x_eq_a))
    val th_up_eq = MP th_up_or (Weak c_in_up th_or_to_eq)
    val up_s3 = def_to_intro (Weak c_in_up th_x_in_kappa_sng_a_iff) (AndR th_up_x_set th_up_eq)
    val th_ctx_up_to_sng = def_to_intro (Weak c_in_up th_x_in_sng_a_iff_kappa) up_s3
    val th_up_sub_sng =
      def_to_intro
        (inst (lo_class e_sng_a) (inst (lo_class e_upair_aa) (Thm.SubDef vX vY vx)))
        (close_forall vx th_ctx_up_to_sng)
    val sng_s1 = def_to_elim (Weak c_in_sng th_x_in_sng_a_iff_kappa) (Ident Fau fm_x_in_sng_a)
    val sng_s2 = def_to_elim (Weak c_in_sng th_x_in_kappa_sng_a_iff) sng_s1
    val th_sng_x_set = and_elim1_I sng_s2
    val th_sng_eq = and_elim2_I sng_s2
    val th_sng_or = Or1R (Fm_EQuote fm_x_eq_a) th_sng_eq
    val sng_s3 = def_to_intro (Weak c_in_sng th_x_in_kappa_upair_aa_iff) (AndR th_sng_x_set th_sng_or)
    val th_ctx_sng_to_up = def_to_intro (Weak c_in_sng th_x_in_upair_aa_iff_kappa) sng_s3
    val th_sng_sub_up =
      def_to_intro
        (inst (lo_class e_upair_aa) (inst (lo_class e_sng_a) (Thm.SubDef vX vY vx)))
        (close_forall vx th_ctx_sng_to_up)
    val th_upair_aa_eq_sng_a =
      def_to_intro
        (inst (lo_class e_sng_a) (inst (lo_class e_upair_aa) (Thm.EqDef vA vB)))
        (AndR th_up_sub_sng th_sng_sub_up)
    val fm_U_pf = EInject (HPPairful ctU)
    val fm_a_in_U = In cta ctU
    val th_ris_up_sng =
      inst (lo_class e_sng_a)
        (inst (lo_class e_upair_aa) (RightInSound vX vY vW))
    val e_sng_B = EInject (CHSingleton ctB)
    val e_succ_B = EInject (CHBinUnion (ctB, e_sng_B))
    val fm_x_in_sng_B = In ctx e_sng_B
    val fm_x_in_B_or_sng = Or fm_x_in_B fm_x_in_sng_B
    val b_bunion_B = (ClassBound vx fm_x_in_B_or_sng)
    val kappa_bunion_B = CKappa (b_bunion_B)
    val th_bunion_B_def =
      inst (lo_class e_sng_B) (inst (lo_class ctB) (Thm.BinUnionDef vX vY vx))
    val th_lis_bunion_B =
      inst (lo_class kappa_bunion_B)
        (inst (lo_class e_succ_B) (LeftInSound vX vY vz))
    val th_x_in_succ_B_iff_kappa =
      inst (lo_class ctx) (MP th_bunion_B_def th_lis_bunion_B)
    val th_x_in_kappa_bunion_B_iff = ComprIff b_bunion_B
    val fm_x_in_succ_B = In ctx e_succ_B
    val c_x_in_succ_B = ctx1 fm_x_in_succ_B
    val su_s1 = def_to_elim (Weak c_x_in_succ_B th_x_in_succ_B_iff_kappa) (Ident Fau fm_x_in_succ_B)
    val su_s2 = def_to_elim (Weak c_x_in_succ_B th_x_in_kappa_bunion_B_iff) su_s1
    val th_ctx_in_succ_to_or = and_elim2_I su_s2
    val th_fa_in_succ_to_or = close_forall vx th_ctx_in_succ_to_or
    val e_succ_a = EInject (CHBinUnion (cta, e_sng_a))
    val e_pair_a_sng = EInject (CHUPair (cta, e_sng_a))
    val e_union_pair = EInject (CHUnion e_pair_a_sng)
    val fm_a_set = Set cta
    val c_a_set = ctx1 fm_a_set
    val th_pair_set_aa =
      MP (AndR (Ident Fau fm_a_set) (Ident Fau fm_a_set))
         (Weak c_a_set (inst (lo_class cta) (inst (lo_class cta) (PairSetAx vA vB))))
    val th_upair_aa_set_unf =
      def_to_elim (Weak c_a_set (inst (lo_class e_upair_aa) (Thm.SetDef vX vY))) th_pair_set_aa
    val c_Y_aset = Ctx_EQuote (XCtx_of_formulas [In e_upair_aa ctY, fm_a_set])
    val th_Y_up_in_Y = InCtx c_a_set (Ident Fau (In e_upair_aa ctY))
    val th_Y_forall_W =
      MP (Weak (ctx1 (In e_upair_aa ctY)) (Weak c_a_set th_upair_aa_eq_sng_a))
         (Weak c_Y_aset th_ris_up_sng)
    val th_Y_sng_in_Y = def_to_elim (inst (lo_class ctY) th_Y_forall_W) th_Y_up_in_Y
    val th_Y_ex_sng = ExisR (Fm_EQuote (In e_sng_a ctY)) (lo_class ctY) vY th_Y_sng_in_Y
    val th_exL_sng = ExisL (Fm_EQuote (In e_upair_aa ctY)) vY vY TClass th_Y_ex_sng
    val th_aset_ex_sng = MP th_upair_aa_set_unf (ImplR th_exL_sng)
    val th_aset_sng_set =
      def_to_intro (Weak c_a_set (inst (lo_class e_sng_a) (Thm.SetDef vX vY))) th_aset_ex_sng
    val fm_y_eq_a = Eq cty cta
    val fm_y_eq_sng = Eq cty e_sng_a
    val fm_y_or = Or fm_y_eq_a fm_y_eq_sng
    val b_pair_as = (ClassBound vy fm_y_or)
    val kappa_pair_as = CKappa (b_pair_as)
    val th_pair_as_def =
      inst (lo_class e_sng_a) (inst (lo_class cta) (Thm.UPairDef va vb vy))
    val th_lis_pair_as =
      inst (lo_class kappa_pair_as)
        (inst (lo_class e_pair_a_sng) (LeftInSound vX vY vz))
    val th_y_in_pair_as_iff_kappa =
      inst (lo_class cty) (MP th_pair_as_def th_lis_pair_as)
    val th_y_in_kappa_pair_as_iff = ComprIff b_pair_as
    val th_id_x_in_X = Ident Fau (In ctx ctX)
    val th_X_sub_X =
      def_to_intro
        (inst (lo_class ctX) (inst (lo_class ctX) (Thm.SubDef vA vB vx)))
        (close_forall vx th_id_x_in_X)
    val th_X_eq_X =
      def_to_intro
        (inst (lo_class ctX) (inst (lo_class ctX) (Thm.EqDef vA vB)))
        (AndR th_X_sub_X th_X_sub_X)
    val th_fa_eq_refl = close_forall_direct vX th_X_eq_X
    val fm_y_set_and_or = And (Set cty) fm_y_or
    val c_y_set_and_or = ctx1 fm_y_set_and_or
    val th_y_to_k_pair =
      def_to_intro (Weak c_y_set_and_or th_y_in_kappa_pair_as_iff) (Ident Fau fm_y_set_and_or)
    val th_y_to_in_pair =
      def_to_intro (Weak c_y_set_and_or th_y_in_pair_as_iff_kappa) th_y_to_k_pair
    val th_fa_y_intro_pair = close_forall vy th_y_to_in_pair
    val th_a_eq_a = Weak c_a_set (inst (lo_class cta) th_fa_eq_refl)
    val th_a_or_in_pair = Or1R (Fm_EQuote (Eq cta e_sng_a)) th_a_eq_a
    val th_aset_a_in_pair =
      MP (AndR (Ident Fau fm_a_set) th_a_or_in_pair)
         (Weak c_a_set (inst (lo_class cta) th_fa_y_intro_pair))
    val th_sng_eq_sng = Weak c_a_set (inst (lo_class e_sng_a) th_fa_eq_refl)
    val th_sng_or_in_pair = Or2R (Fm_EQuote (Eq e_sng_a cta)) th_sng_eq_sng
    val th_aset_sng_in_pair =
      MP (AndR th_aset_sng_set th_sng_or_in_pair)
         (Weak c_a_set (inst (lo_class e_sng_a) th_fa_y_intro_pair))
    val fm_y_in_pair = In cty e_pair_a_sng
    val fm_x_in_y = In ctx cty
    val fm_ex_y_pair = Exis (TyVariable_id (vy, TClass)) (And fm_y_in_pair fm_x_in_y)
    val b_uunion = (ClassBound vx fm_ex_y_pair)
    val kappa_uunion = CKappa (b_uunion)
    val th_uunion_def =
      inst (lo_class e_pair_a_sng) (Thm.UnaryUnionDef vK vx vy)
    val th_lis_uunion =
      inst (lo_class kappa_uunion)
        (inst (lo_class e_union_pair) (LeftInSound vX vY vz))
    val th_x_in_uunion_iff_kappa =
      inst (lo_class ctx) (MP th_uunion_def th_lis_uunion)
    val th_x_in_kappa_uunion_iff = ComprIff b_uunion
    val fm_x_in_a = In ctx cta
    val fm_x_in_succ_a = In ctx e_succ_a
    val c_xa_aset = Ctx_EQuote (XCtx_of_formulas [fm_x_in_a, fm_a_set])
    val th_xa_in_a = InCtx c_a_set (Ident Fau fm_x_in_a)
    val th_xa_x_set = in_to_set ctx cta th_xa_in_a
    val th_xa_a_in_pair = Weak (ctx1 fm_x_in_a) th_aset_a_in_pair
    val th_xa_ex_y =
      ExisR (Fm_EQuote (And fm_y_in_pair fm_x_in_y)) (lo_class cta) vy
        (AndR th_xa_a_in_pair th_xa_in_a)
    val th_xa_in_uunion =
      def_to_intro
        (Weak c_xa_aset th_x_in_uunion_iff_kappa)
        (def_to_intro (Weak c_xa_aset th_x_in_kappa_uunion_iff) (AndR th_xa_x_set th_xa_ex_y))
    val c_xsng_aset = Ctx_EQuote (XCtx_of_formulas [fm_x_in_sng_a, fm_a_set])
    val th_xsng_in_sng = InCtx c_a_set (Ident Fau fm_x_in_sng_a)
    val th_xsng_x_set = in_to_set ctx e_sng_a th_xsng_in_sng
    val th_xsng_sng_in_pair = Weak (ctx1 fm_x_in_sng_a) th_aset_sng_in_pair
    val th_xsng_ex_y =
      ExisR (Fm_EQuote (And fm_y_in_pair fm_x_in_y)) (lo_class e_sng_a) vy
        (AndR th_xsng_sng_in_pair th_xsng_in_sng)
    val th_xsng_in_uunion =
      def_to_intro
        (Weak c_xsng_aset th_x_in_uunion_iff_kappa)
        (def_to_intro (Weak c_xsng_aset th_x_in_kappa_uunion_iff) (AndR th_xsng_x_set th_xsng_ex_y))
    val th_or_in_uunion = OrL th_xa_in_uunion th_xsng_in_uunion
    val c_xsucc_aset = Ctx_EQuote (XCtx_of_formulas [fm_x_in_succ_a, fm_a_set])
    val th_xsa_in_succ = InCtx c_a_set (Ident Fau fm_x_in_succ_a)
    val th_xsa_or =
      MP th_xsa_in_succ
         (Weak c_xsucc_aset
           (inst (lo_class ctx)
             (inst (lo_class cta) (close_forall_direct vB th_fa_in_succ_to_or))))
    val th_xsa_in_uunion =
      MP th_xsa_or (Weak (ctx1 fm_x_in_succ_a) (ImplR th_or_in_uunion))
    val th_aset_succ_sub_uunion =
      def_to_intro
        (Weak c_a_set (inst (lo_class e_union_pair) (inst (lo_class e_succ_a) (Thm.SubDef vX vY vx))))
        (close_forall vx th_xsa_in_uunion)
    val fm_x_in_uunion = In ctx e_union_pair
    val fm_x_in_a_or_sng = Or fm_x_in_a fm_x_in_sng_a
    val b_bunion_a = (ClassBound vx fm_x_in_a_or_sng)
    val kappa_bunion_a = CKappa (b_bunion_a)
    val th_bunion_a_def =
      inst (lo_class e_sng_a) (inst (lo_class cta) (Thm.BinUnionDef vA vB vx))
    val th_lis_bunion_a =
      inst (lo_class kappa_bunion_a)
        (inst (lo_class e_succ_a) (LeftInSound vX vY vz))
    val th_x_in_succ_a_iff_kappa =
      inst (lo_class ctx) (MP th_bunion_a_def th_lis_bunion_a)
    val th_x_in_kappa_bunion_a_iff = ComprIff b_bunion_a
    val c_yeqa_xy = Ctx_EQuote (XCtx_of_formulas [fm_y_eq_a, fm_x_in_y])
    val th_ya_eq = InCtx (ctx1 fm_x_in_y) (Ident Fau fm_y_eq_a)
    val th_ya_x_in_y = Weak (ctx1 fm_y_eq_a) (Ident Fau fm_x_in_y)
    val th_ya_x_set = in_to_set ctx cty th_ya_x_in_y
    val th_lis_y_a =
      inst (lo_class cta) (inst (lo_class cty) (LeftInSound vX vY vz))
    val th_ya_forall_z = MP th_ya_eq (Weak c_yeqa_xy th_lis_y_a)
    val th_ya_x_in_a = def_to_elim (inst (lo_class ctx) th_ya_forall_z) th_ya_x_in_y
    val th_ya_or = Or1R (Fm_EQuote fm_x_in_sng_a) th_ya_x_in_a
    val th_ya_in_succ =
      def_to_intro
        (Weak c_yeqa_xy th_x_in_succ_a_iff_kappa)
        (def_to_intro (Weak c_yeqa_xy th_x_in_kappa_bunion_a_iff) (AndR th_ya_x_set th_ya_or))
    val c_yeqsng_xy = Ctx_EQuote (XCtx_of_formulas [fm_y_eq_sng, fm_x_in_y])
    val th_ys_eq = InCtx (ctx1 fm_x_in_y) (Ident Fau fm_y_eq_sng)
    val th_ys_x_in_y = Weak (ctx1 fm_y_eq_sng) (Ident Fau fm_x_in_y)
    val th_ys_x_set = in_to_set ctx cty th_ys_x_in_y
    val th_lis_y_sng =
      inst (lo_class e_sng_a) (inst (lo_class cty) (LeftInSound vX vY vz))
    val th_ys_forall_z = MP th_ys_eq (Weak c_yeqsng_xy th_lis_y_sng)
    val th_ys_x_in_sng = def_to_elim (inst (lo_class ctx) th_ys_forall_z) th_ys_x_in_y
    val th_ys_or = Or2R (Fm_EQuote fm_x_in_a) th_ys_x_in_sng
    val th_ys_in_succ =
      def_to_intro
        (Weak c_yeqsng_xy th_x_in_succ_a_iff_kappa)
        (def_to_intro (Weak c_yeqsng_xy th_x_in_kappa_bunion_a_iff) (AndR th_ys_x_set th_ys_or))
    val th_yor_xy_to_succ = OrL th_ya_in_succ th_ys_in_succ
    val fm_ypair_and_xy = And fm_y_in_pair fm_x_in_y
    val c_ypair_xy = ctx1 fm_ypair_and_xy
    val th_ypx_id = Ident Fau fm_ypair_and_xy
    val th_ypx_in_pair = and_elim1_I th_ypx_id
    val th_ypx_x_in_y = and_elim2_I th_ypx_id
    val th_ypx_or =
      and_elim2_I
        (def_to_elim
          (Weak c_ypair_xy th_y_in_kappa_pair_as_iff)
          (def_to_elim (Weak c_ypair_xy th_y_in_pair_as_iff_kappa) th_ypx_in_pair))
    val th_ypx_to_succ =
      MP th_ypx_or
         (MP th_ypx_x_in_y (Weak c_ypair_xy (ImplR (ImplR th_yor_xy_to_succ))))
    val th_ex_y_to_succ =
      ImplR (ExisL (Fm_EQuote fm_ypair_and_xy) vy vy TClass th_ypx_to_succ)
    val c_xuunion = ctx1 fm_x_in_uunion
    val th_xu_id = Ident Fau fm_x_in_uunion
    val th_xu_ex =
      and_elim2_I
        (def_to_elim
          (Weak c_xuunion th_x_in_kappa_uunion_iff)
          (def_to_elim (Weak c_xuunion th_x_in_uunion_iff_kappa) th_xu_id))
    val th_xu_in_succ = MP th_xu_ex (Weak c_xuunion th_ex_y_to_succ)
    val th_uunion_sub_succ =
      def_to_intro
        (inst (lo_class e_succ_a) (inst (lo_class e_union_pair) (Thm.SubDef vX vY vx)))
        (close_forall vx th_xu_in_succ)
    val th_aset_succ_eq_uunion =
      def_to_intro
        (Weak c_a_set (inst (lo_class e_union_pair) (inst (lo_class e_succ_a) (Thm.EqDef vA vB))))
        (AndR th_aset_succ_sub_uunion (Weak c_a_set th_uunion_sub_succ))
    val th_fa_succ_eq_union_pair = close_forall va th_aset_succ_eq_uunion
    (* Step 1b: ((isPairful(U) /\ forall x, (x in U -> U(x) in U)) /\ (a in U)) -> ((a u {a}) in U) *)
    val fm_u_union_closed =
      Fora (TyVariable_id (vx, TClass))
        (Impl (In ctx ctU) (In (EInject (CHUnion ctx)) ctU))
    val fm_pf_uc_a = And (And fm_U_pf fm_u_union_closed) fm_a_in_U
    val c_pf_uc_a = ctx1 fm_pf_uc_a
    val th_puca_id = Ident Fau fm_pf_uc_a
    val th_puca_pf_uc = and_elim1_I th_puca_id
    val th_puca_pf = and_elim1_I th_puca_pf_uc
    val th_puca_uc = and_elim2_I th_puca_pf_uc
    val th_puca_a_in_U = and_elim2_I th_puca_id
    val th_puca_pair_in_U =
      and_elim2_I
        (MP (AndR th_puca_pf th_puca_a_in_U)
            (Weak c_pf_uc_a (inst (lo_class cta) (inst (lo_class ctU) th_step1b_pairs))))
    val th_puca_uunion_in_U =
      MP th_puca_pair_in_U (inst (lo_class e_pair_a_sng) th_puca_uc)
    val th_puca_a_set = in_to_set cta ctU th_puca_a_in_U
    val th_puca_succ_eq =
      MP th_puca_a_set (Weak c_pf_uc_a (inst (lo_class cta) th_fa_succ_eq_union_pair))
    val th_ris_succ_uunion =
      inst (lo_class e_union_pair)
        (inst (lo_class e_succ_a) (RightInSound vX vY vW))
    val th_puca_forall_W = MP th_puca_succ_eq (Weak c_pf_uc_a th_ris_succ_uunion)
    val th_puca_succ_in_U =
      def_to_intro (inst (lo_class ctU) th_puca_forall_W) th_puca_uunion_in_U
    val th_step1b_succ_in_u =
      close_forall_direct vU (close_forall va th_puca_succ_in_U)
    (* ---------------------------------------------------------------------- *)
    (* The ordinal trace contains zero and is closed under ordinal successor. *)
    val c_uuc = ctx1 fm_U_univ
    val th_uuc_univ = Ident Fau fm_U_univ
    val th_uuc_kappa_ord = MP th_uuc_univ (Weak c_uuc (inst (lo_class ctU) th_step0_univ_inter_on_ord))
    val th_uuc_emp_all = MP th_uuc_univ (Weak c_uuc (inst (lo_class ctU) th_step0_univ_emp))
    val th_uuc_kappa_neq_emp = and_elim2_I (and_elim2_I th_uuc_emp_all)
    val c_Bk_uuc = Ctx_EQuote (XCtx_of_formulas [fm_B_in_kappa, fm_U_univ])
    val th_Bku_in_kappa = InCtx c_uuc (Ident Fau fm_B_in_kappa)
    val th_Bku_in_U_and_On =
      def_to_elim (Weak c_Bk_uuc (bininter_iff_at ctU eOn ctB)) th_Bku_in_kappa
    val th_Bku_in_U = and_elim1_I th_Bku_in_U_and_On
    val th_Bku_in_On = and_elim2_I th_Bku_in_U_and_On
    val th_Bku_ord =
      MP th_Bku_in_On (Weak c_Bk_uuc (inst (lo_class ctB) th_fa_in_on_to_ord))
    val th_Bku_succ_ord =
      MP th_Bku_ord (Weak c_Bk_uuc (inst (lo_class ctB) th_fa_ord_succ_is_ord))
    val th_Bku_succ_in_U = let
      open SeqKitBase
      val universe = lift [fm_B_in_kappa, fm_U_univ] th_uuc_univ
      val powIn = use (allE (universe_elim_powerful_unfolded ctU universe) [ctB]) th_Bku_in_U
      val trans = andE1 (fwd (unf def_ordinal_class_cert [ctB]) th_Bku_ord)
      val bound = use (allE thm_transitive_successor_sub_power [ctB]) trans
      val hereditary = universe_elim_hereditary_unfolded ctU universe
      val down = use (allE hereditary [EInject (CHPower ctB)]) powIn
    in use (allE down [e_succ_B]) bound end
    val th_Bku_succ_set = in_to_set e_succ_B ctU th_Bku_succ_in_U
    val th_Bku_succ_in_On =
      MP (AndR th_Bku_succ_set th_Bku_succ_ord)
         (Weak c_Bk_uuc (inst (lo_class e_succ_B) th_fa_set_ord_to_in_on))
    val th_Bku_succ_in_kappa =
      def_to_intro
        (Weak c_Bk_uuc (bininter_iff_at ctU eOn e_succ_B))
        (AndR th_Bku_succ_in_U th_Bku_succ_in_On)
    val th_uuc_fa_B_succ = close_forall vB th_Bku_succ_in_kappa
    val th_lim_def_kappa =
      inst (lo_class eKappa) (Thm.PedestalDef def_nonempty_limit_ord_cert [vA])
    val th_uuc_limit_kappa =
      def_to_intro
        (Weak c_uuc th_lim_def_kappa)
        (AndR (def_to_intro
          (Weak c_uuc (inst (lo_class eKappa) (EqSubst.expanded_cached def_limit_ord_cert [vA,vB])))
          (AndR th_uuc_kappa_ord th_uuc_fa_B_succ)) th_uuc_kappa_neq_emp)
    val th_step1c_kappa_limit = close_forall vU th_uuc_limit_kappa
in
val thm_step1b_succ_eq_union_pair = th_fa_succ_eq_union_pair;
val thm_step1b_succ_in_u = th_step1b_succ_in_u;
val thm_step1c_kappa_is_limit_ord = th_step1c_kappa_limit;
end;

val thm_step0_transitive_inter_on_is_ordinal = DefGen.verify "lem_transitive_inter_ordinals_is_ordinal" thm_step0_transitive_inter_on_is_ordinal;
val thm_step1c_kappa_is_limit_ord = Thm.name_theorem "thm_universe_inter_on_is_limit_ordinal" thm_step1c_kappa_is_limit_ord;  (* #8220: cited by name *)
val thm_step0_universe_inter_on_is_ordinal = Thm.name_theorem "thm_universe_inter_on_is_ordinal" thm_step0_universe_inter_on_is_ordinal;  (* #8220: cited by name *)
