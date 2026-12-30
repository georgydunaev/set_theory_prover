(* The restriction of a class to a domain. *)
use "mktd1/library/checked_twice.ML";
use "mktd1/library/binary_intersection.ML";
use "mktd1/library/recursion_definitions.ML";

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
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
    (* 0. Definition theorems *)
    val th_def_restr = Thm.PedestalDef def_domain_restriction_cert [vF, vA, vz]
    val th_def_restr_XY = Thm.PedestalDef def_domain_restriction_cert [vX, vY, vz]
in
val def_domain_restriction_instance = th_def_restr;
end;

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_def_restr_XY = Thm.PedestalDef def_domain_restriction_cert [vX, vY, vz]
    (* 1. Restriction membership characterization:
          forall X Y z, (z in Restrict(X, Y)) <-> ((z in X) /\ (pr1(z) in Y)) *)
    fun restrict_iff_for (F_t: Class.Expression) (A_t: Class.Expression) : Thm =
      let
        val eR = eRestrict (F_t, A_t)
        val fm_body = And (In ctz F_t) (In (ePr1 ctz) A_t)
        val b_r = (ClassBound vz fm_body)
        val kappa_r = CKappa (b_r)
        val th_r_def = inst (lo_class A_t) (inst (lo_class F_t) th_def_restr_XY)
        val th_lis =
          inst (lo_class kappa_r) (inst (lo_class eR) (LeftInSound vU vV vx))
        val th_z_in_r_iff_k = inst (lo_class ctz) (MP th_r_def th_lis)
        val th_z_in_k_iff = ComprIff b_r

        val fm_lhs = In ctz eR
        val c_lhs = ctx1 fm_lhs
        val c_rhs = ctx1 fm_body

        val s1 = def_to_elim (Weak c_lhs th_z_in_r_iff_k) (Ident Fau fm_lhs)
        val s2 = def_to_elim (Weak c_lhs th_z_in_k_iff) s1
        val th_lhs_to_rhs = and_elim2_I s2

        val th_rhs_id = Ident Fau fm_body
        val th_z_in_F = and_elim1_I th_rhs_id
        val th_z_set = in_to_set ctz F_t th_z_in_F
        val r1 = def_to_intro (Weak c_rhs th_z_in_k_iff) (AndR th_z_set th_rhs_id)
        val th_rhs_to_lhs = def_to_intro (Weak c_rhs th_z_in_r_iff_k) r1
      in
        DefGen.iff_intro (ImplR th_lhs_to_rhs) (ImplR th_rhs_to_lhs)
      end
    val th_in_restrict_iff =
      close_forall_direct vP
        (close_forall_direct vQ
          (close_forall_direct vz (restrict_iff_for ctP ctQ)))
    (* 2. Restriction is a subclass:
          forall F A, Restrict(F, A) c= F *)
    val eR_FA = eRestrict (ctF, ctA)
    val fm_z_in_RFA = In ctz eR_FA
    val c_z_RFA = ctx1 fm_z_in_RFA
    val th_z_RFA_unf =
      def_to_elim
        (Weak c_z_RFA
          (inst (lo_class ctz) (inst (lo_class ctA) (inst (lo_class ctF) th_in_restrict_iff))))
        (Ident Fau fm_z_in_RFA)
    val th_z_in_F_from_RFA = and_elim1_I th_z_RFA_unf
    val th_restr_sub_F =
      def_to_intro
        (inst (lo_class ctF) (inst (lo_class eR_FA) (Thm.SubDef vX vY vz)))
        (close_forall vz th_z_in_F_from_RFA)
    val th_restrict_subclass =
      close_forall_direct vF (close_forall_direct vA th_restr_sub_F)
    (* 3. Restriction monotonicity in the domain:
          forall F A B, (A c= B) -> (Restrict(F, A) c= Restrict(F, B)) *)
    val eR_FB = eRestrict (ctF, ctB)
    val fm_A_sub_B = Sub ctA ctB
    val c_AsubB = ctx1 fm_A_sub_B
    val c_zRFA_AsubB = Ctx_EQuote (XCtx_of_formulas [fm_z_in_RFA, fm_A_sub_B])
    val th_zm_in_RFA = InCtx c_AsubB (Ident Fau fm_z_in_RFA)
    val th_zm_AsubB = Weak (ctx1 fm_z_in_RFA) (Ident Fau fm_A_sub_B)
    val th_zm_unf =
      def_to_elim
        (Weak c_zRFA_AsubB
          (inst (lo_class ctz) (inst (lo_class ctA) (inst (lo_class ctF) th_in_restrict_iff))))
        th_zm_in_RFA
    val th_zm_z_in_F = and_elim1_I th_zm_unf
    val th_zm_pr1_in_A = and_elim2_I th_zm_unf
    val th_zm_AsubB_unf =
      def_to_elim
        (Weak c_zRFA_AsubB (inst (lo_class ctB) (inst (lo_class ctA) (Thm.SubDef vX vY va))))
        th_zm_AsubB
    val th_zm_pr1_in_B = MP th_zm_pr1_in_A (inst (lo_class (ePr1 ctz)) th_zm_AsubB_unf)
    val th_zm_in_RFB =
      def_to_intro
        (Weak c_zRFA_AsubB
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctF) th_in_restrict_iff))))
        (AndR th_zm_z_in_F th_zm_pr1_in_B)
    val th_AsubB_RFA_sub_RFB =
      def_to_intro
        (Weak c_AsubB (inst (lo_class eR_FB) (inst (lo_class eR_FA) (Thm.SubDef vX vY vz))))
        (close_forall vz th_zm_in_RFB)
    val th_restrict_mono =
      close_forall_direct vF
        (close_forall_direct vA (close_forall vB th_AsubB_RFA_sub_RFB))
    (* 4. Iterated restriction law:
          forall F A B, Restrict(Restrict(F, A), B) = Restrict(F, A n B) *)
    val eR_RFA_B = eRestrict (eR_FA, ctB)
    val eAnB = EInject (CHBinInter (ctA, ctB))
    val eR_F_AnB = eRestrict (ctF, eAnB)
    (* Direction 1: z in Restrict(Restrict(F, A), B) -> z in Restrict(F, A n B) *)
    val fm_z_in_RR = In ctz eR_RFA_B
    val c_zRR = ctx1 fm_z_in_RR
    val th_zrr_unf1 =
      def_to_elim
        (Weak c_zRR
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class eR_FA) th_in_restrict_iff))))
        (Ident Fau fm_z_in_RR)
    val th_zrr_in_RFA = and_elim1_I th_zrr_unf1
    val th_zrr_pr1_in_B = and_elim2_I th_zrr_unf1
    val th_zrr_unf2 =
      def_to_elim
        (Weak c_zRR
          (inst (lo_class ctz) (inst (lo_class ctA) (inst (lo_class ctF) th_in_restrict_iff))))
        th_zrr_in_RFA
    val th_zrr_in_F = and_elim1_I th_zrr_unf2
    val th_zrr_pr1_in_A = and_elim2_I th_zrr_unf2
    val th_zrr_pr1_in_AnB =
      def_to_intro
        (Weak c_zRR
          (inst (lo_class (ePr1 ctz)) (inst (lo_class ctB) (inst (lo_class ctA) thm_in_bininter_iff))))
        (AndR th_zrr_pr1_in_A th_zrr_pr1_in_B)
    val th_zrr_in_RFAnB =
      def_to_intro
        (Weak c_zRR
          (inst (lo_class ctz) (inst (lo_class eAnB) (inst (lo_class ctF) th_in_restrict_iff))))
        (AndR th_zrr_in_F th_zrr_pr1_in_AnB)
    val th_RR_sub_RFAnB =
      def_to_intro
        (inst (lo_class eR_F_AnB) (inst (lo_class eR_RFA_B) (Thm.SubDef vX vY vz)))
        (close_forall vz th_zrr_in_RFAnB)
    (* Direction 2: z in Restrict(F, A n B) -> z in Restrict(Restrict(F, A), B) *)
    val fm_z_in_RFAnB = In ctz eR_F_AnB
    val c_zRFAnB = ctx1 fm_z_in_RFAnB
    val th_zra_unf1 =
      def_to_elim
        (Weak c_zRFAnB
          (inst (lo_class ctz) (inst (lo_class eAnB) (inst (lo_class ctF) th_in_restrict_iff))))
        (Ident Fau fm_z_in_RFAnB)
    val th_zra_in_F = and_elim1_I th_zra_unf1
    val th_zra_pr1_in_AnB = and_elim2_I th_zra_unf1
    val th_zra_pr1_AB =
      def_to_elim
        (Weak c_zRFAnB
          (inst (lo_class (ePr1 ctz)) (inst (lo_class ctB) (inst (lo_class ctA) thm_in_bininter_iff))))
        th_zra_pr1_in_AnB
    val th_zra_pr1_in_A = and_elim1_I th_zra_pr1_AB
    val th_zra_pr1_in_B = and_elim2_I th_zra_pr1_AB
    val th_zra_in_RFA =
      def_to_intro
        (Weak c_zRFAnB
          (inst (lo_class ctz) (inst (lo_class ctA) (inst (lo_class ctF) th_in_restrict_iff))))
        (AndR th_zra_in_F th_zra_pr1_in_A)
    val th_zra_in_RR =
      def_to_intro
        (Weak c_zRFAnB
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class eR_FA) th_in_restrict_iff))))
        (AndR th_zra_in_RFA th_zra_pr1_in_B)
    val th_RFAnB_sub_RR =
      def_to_intro
        (inst (lo_class eR_RFA_B) (inst (lo_class eR_F_AnB) (Thm.SubDef vX vY vz)))
        (close_forall vz th_zra_in_RR)
    val th_RR_eq_RFAnB =
      def_to_intro
        (inst (lo_class eR_F_AnB) (inst (lo_class eR_RFA_B) (Thm.EqDef vX vY)))
        (AndR th_RR_sub_RFAnB th_RFAnB_sub_RR)
    val th_restrict_inter_eq =
      close_forall_direct vF
        (close_forall_direct vA (close_forall_direct vB th_RR_eq_RFAnB))
in
val thm_in_restrict_iff = th_in_restrict_iff;
val thm_restrict_subclass = th_restrict_subclass;
val thm_restrict_mono = th_restrict_mono;
val thm_restrict_inter_eq = th_restrict_inter_eq;
end;

(* named for later proofs, as in class_equality.ML *)
val thm_restrict_subclass = DefGen.verify "lem_restriction_is_subclass" thm_restrict_subclass;

val () = List.app (verified_twice "a theorem of domain_restriction.ML is not proved again")
  [thm_in_restrict_iff,
   thm_restrict_subclass,
   thm_restrict_mono,
   thm_restrict_inter_eq,
   def_domain_restriction_instance];
