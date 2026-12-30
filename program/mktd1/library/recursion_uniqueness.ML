(* The solution of a recursion on the ordinals is unique. *)
use "mktd1/library/recursion_coherence.ML";

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_restrict_eq_from_below = thm_restrict_eq_from_below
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
    val ePr1z = ePr1 ctz
    val fm_C_in_B = In ctC ctB
    val fm_C_in_A = In ctC ctA
    val eFA = EInject (CHValOf (ctF, ctA))
    val eRFA = eRestrict (ctF, ctA)
    val eG_RFA = EInject (CHValOf (ctG, eRFA))
    val eFB = EInject (CHValOf (ctF, ctB))
    val eRFB = eRestrict (ctF, ctB)
    val fm_A_in_On = In ctA eOn
    (* 7. Entry thm_transfinite_recursion_uniqueness (Step 4 â Uniqueness of Transfinite Recursion on ON):
          First prove the single-step lemma `thm_transfinite_recursion_uniqueness_step`,
          and then discharge `Restrict(F, B) = Restrict(H, B)` by genuine transfinite
          epsilon-induction (`EpsIndAx`) on `ON`! *)
    val eHB = EInject (CHValOf (ctH, ctB))
    val eHA = EInject (CHValOf (ctH, ctA))
    val eRHB = eRestrict (ctH, ctB)
    val eRHA = eRestrict (ctH, ctA)
    val eGX = EInject (CHValOf (ctG, ctX))
    val fm_F_rec_law =
      Fora (TyVariable_id (vB, TClass))
        (Fora (TyVariable_id (vX, TClass))
          (Impl (And (In ctB eOn) (Eq ctX eRFB)) (Eq eFB eGX)))
    val fm_H_rec_law =
      Fora (TyVariable_id (vB, TClass))
        (Fora (TyVariable_id (vX, TClass))
          (Impl (And (In ctB eOn) (Eq ctX eRHB)) (Eq eHB eGX)))
    val fm_RFA_eq_RHA = Eq eRFA eRHA
    val fm_uniq_hyp =
      And (And fm_F_rec_law fm_H_rec_law)
          (And fm_A_in_On fm_RFA_eq_RHA)
    val c_uniq = ctx1 fm_uniq_hyp
    val th_uq_id = Ident Fau fm_uniq_hyp
    val th_uq_laws = and_elim1_I th_uq_id
    val th_uq_F_law = and_elim1_I th_uq_laws
    val th_uq_H_law = and_elim2_I th_uq_laws
    val th_uq_A_props = and_elim2_I th_uq_id
    val th_uq_A_in_On = and_elim1_I th_uq_A_props
    val th_uq_RFA_eq_RHA = and_elim2_I th_uq_A_props
    val th_RFA_eq_self = Weak c_uniq (inst (lo_class eRFA) thm_eq_refl)
    val th_uq_FA_eq_GRFA =
      MP (AndR th_uq_A_in_On th_RFA_eq_self)
         (inst (lo_class eRFA) (inst (lo_class ctA) th_uq_F_law))
    val th_uq_HA_eq_GRFA =
      MP (AndR th_uq_A_in_On th_uq_RFA_eq_RHA)
         (inst (lo_class eRFA) (inst (lo_class ctA) th_uq_H_law))
    val th_uq_GRFA_eq_HA =
      MP th_uq_HA_eq_GRFA
         (Weak c_uniq (inst (lo_class eG_RFA) (inst (lo_class eHA) thm_eq_sym)))
    val th_uq_FA_eq_HA =
      MP (AndR th_uq_FA_eq_GRFA th_uq_GRFA_eq_HA)
         (Weak c_uniq
           (inst (lo_class eHA) (inst (lo_class eG_RFA) (inst (lo_class eFA) thm_eq_trans))))
    val th_transfinite_recursion_uniqueness_step =
      close_forall_direct vG
        (close_forall_direct vF
          (close_forall_direct vH (close_forall vA th_uq_FA_eq_HA)))
    (* Full EpsIndAx proof of Step 4 (`thm_transfinite_recursion_uniqueness`):
       Define K4 = { B : Class | (B in ON) -> (valOf(F, B) = valOf(H, B)) }.
       Using transitivity of ON (`thm_on_is_transitive`), prove Pow(K4) c= K4,
       apply EpsIndAx K4 to get V c= K4, and conclude for any A in On that
       Restrict(F, A) = Restrict(H, A) and valOf(F, A) = valOf(H, A)
       WITHOUT assuming Restrict(F, A) = Restrict(H, A) in the hypothesis! *)
    val fm_rel_coh_FH_allB =
      Fora (TyVariable_id (vz, TClass))
        (Impl
          (Eq (EInject (CHValOf (ctF, ePr1z)))
              (EInject (CHValOf (ctH, ePr1z))))
          (Iff (In ctz ctF) (In ctz ctH)))
    val fm_full_uniq_hyp =
      And (And fm_F_rec_law fm_H_rec_law)
          (And fm_rel_coh_FH_allB fm_A_in_On)
    val c_funiq = ctx1 fm_full_uniq_hyp
    val th_fu_id = Ident Fau fm_full_uniq_hyp
    val th_fu_laws = and_elim1_I th_fu_id
    val th_fu_rest = and_elim2_I th_fu_id
    val th_fu_rel_coh = and_elim1_I th_fu_rest
    val th_fu_A_in_On = and_elim2_I th_fu_rest
    val fm_B_in_On = In ctB eOn
    val fm_K4_body = Impl fm_B_in_On (Eq eFB eHB)
    val b_K4 = (ClassBound vB fm_K4_body)
    val eK4 = CKappa (b_K4)
    val ePowK4 = EInject (CHPower eK4)
    val th_fa_B_K4_iff = close_forall_direct vB (ComprIff b_K4)
    val th_C_in_K4_iff = inst (lo_class ctC) th_fa_B_K4_iff
    (* Show [B in Pow(K4), fm_full_uniq_hyp] |- B in K4 *)
    val fm_B_in_PowK4 = In ctB ePowK4
    val c_BPowK4 = Ctx_EQuote (XCtx_of_formulas [fm_B_in_PowK4, fm_full_uniq_hyp])
    val th_bpk4_in = InCtx c_funiq (Ident Fau fm_B_in_PowK4)
    val th_bpk4_unf =
      def_to_elim
        (Weak c_BPowK4 (inst (lo_class ctB) (inst (lo_class eK4) thm_in_power_iff)))
        th_bpk4_in
    val th_bpk4_B_set = and_elim1_I th_bpk4_unf
    val th_bpk4_B_sub_K4 = and_elim2_I th_bpk4_unf
    val c_BOn_BPowK4 = Ctx_EQuote (XCtx_of_formulas [fm_B_in_On, fm_B_in_PowK4, fm_full_uniq_hyp])
    val th_bb4_B_in_On = InCtx c_BPowK4 (Ident Fau fm_B_in_On)
    val th_bb4_On_tr_unf =
      def_to_elim
        (Weak c_BOn_BPowK4 (inst (lo_class eOn) (Thm.TransDef vA vX)))
        (Weak c_BOn_BPowK4 thm_on_is_transitive)
    val th_bb4_B_sub_On = MP th_bb4_B_in_On (inst (lo_class ctB) th_bb4_On_tr_unf)
    val c_CB_BOn = Ctx_EQuote (XCtx_of_formulas [fm_C_in_B, fm_B_in_On, fm_B_in_PowK4, fm_full_uniq_hyp])
    val th_cb4_C_in_B = InCtx c_BOn_BPowK4 (Ident Fau fm_C_in_B)
    val th_cb4_B_sub_On_unf =
      def_to_elim
        (Weak c_CB_BOn (inst (lo_class eOn) (inst (lo_class ctB) (Thm.SubDef vX vY va))))
        (Weak (ctx1 fm_C_in_B) th_bb4_B_sub_On)
    val th_cb4_C_in_On = MP th_cb4_C_in_B (inst (lo_class ctC) th_cb4_B_sub_On_unf)
    val th_cb4_B_sub_K4_unf =
      def_to_elim
        (Weak c_CB_BOn (inst (lo_class eK4) (inst (lo_class ctB) (Thm.SubDef vX vY va))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_C_in_B, fm_B_in_On])) th_bpk4_B_sub_K4)
    val th_cb4_C_in_K4 = MP th_cb4_C_in_B (inst (lo_class ctC) th_cb4_B_sub_K4_unf)
    val th_cb4_K4_imp =
      and_elim2_I (def_to_elim (Weak c_CB_BOn th_C_in_K4_iff) th_cb4_C_in_K4)
    val th_cb4_FC_eq_HC = MP th_cb4_C_in_On th_cb4_K4_imp
    val th_bb4_all_C_eq = close_forall vC th_cb4_FC_eq_HC
    val th_bb4_rel_coh_B =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_On, fm_B_in_PowK4])) th_fu_rel_coh
    val th_bb4_RFB_eq_RHB =
      MP (AndR th_bb4_rel_coh_B th_bb4_all_C_eq)
         (Weak c_BOn_BPowK4
           (inst (lo_class ctB) (inst (lo_class ctH) (inst (lo_class ctF) th_restrict_eq_from_below))))
    val th_bb4_step_hyp =
      AndR (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_On, fm_B_in_PowK4])) th_fu_laws)
           (AndR th_bb4_B_in_On th_bb4_RFB_eq_RHB)
    val th_bb4_FB_eq_HB =
      MP th_bb4_step_hyp
         (Weak c_BOn_BPowK4
           (inst (lo_class ctB)
             (inst (lo_class ctH)
               (inst (lo_class ctF)
                 (inst (lo_class ctG) th_transfinite_recursion_uniqueness_step)))))
    val th_bpk4_K4_body = ImplR th_bb4_FB_eq_HB
    val th_bpk4_B_in_K4 =
      def_to_intro
        (Weak c_BPowK4 (ComprIff b_K4))
        (AndR th_bpk4_B_set th_bpk4_K4_body)
    val th_fu_PowK4_sub_K4 =
      def_to_intro
        (Weak c_funiq (inst (lo_class eK4) (inst (lo_class ePowK4) (Thm.SubDef vX vY vB))))
        (close_forall vB th_bpk4_B_in_K4)
    val th_fu_V_sub_K4 =
      MP th_fu_PowK4_sub_K4 (Weak c_funiq (EpsIndAx eK4))
    val th_fu_V_sub_K4_unf =
      def_to_elim
        (Weak c_funiq (inst (lo_class eK4) (inst (lo_class eSets) (Thm.SubDef vX vY va))))
        th_fu_V_sub_K4
    val th_fu_A_sub_On =
      MP th_fu_A_in_On
         (inst (lo_class ctA)
           (def_to_elim (Weak c_funiq (inst (lo_class eOn) (Thm.TransDef vA vX)))
             (Weak c_funiq thm_on_is_transitive)))
    val c_CA_funiq = Ctx_EQuote (XCtx_of_formulas [fm_C_in_A, fm_full_uniq_hyp])
    val th_ca4_C_in_A = InCtx c_funiq (Ident Fau fm_C_in_A)
    val th_ca4_A_sub_On_unf =
      def_to_elim
        (Weak c_CA_funiq (inst (lo_class eOn) (inst (lo_class ctA) (Thm.SubDef vX vY va))))
        (Weak (ctx1 fm_C_in_A) th_fu_A_sub_On)
    val th_ca4_C_in_On = MP th_ca4_C_in_A (inst (lo_class ctC) th_ca4_A_sub_On_unf)
    val th_ca4_C_set = in_to_set ctC ctA th_ca4_C_in_A
    val th_ca4_C_in_V = set_to_in_V ctC th_ca4_C_set
    val th_ca4_C_in_K4 =
      MP th_ca4_C_in_V (inst (lo_class ctC) (Weak (ctx1 fm_C_in_A) th_fu_V_sub_K4_unf))
    val th_ca4_K4_imp =
      and_elim2_I (def_to_elim (Weak c_CA_funiq th_C_in_K4_iff) th_ca4_C_in_K4)
    val th_ca4_FC_eq_HC = MP th_ca4_C_in_On th_ca4_K4_imp
    val th_fu_all_C_in_A_eq = close_forall vC th_ca4_FC_eq_HC
    val th_fu_rel_coh_A = th_fu_rel_coh
    val th_fu_RFA_eq_RHA =
      MP (AndR th_fu_rel_coh_A th_fu_all_C_in_A_eq)
         (Weak c_funiq
           (inst (lo_class ctA) (inst (lo_class ctH) (inst (lo_class ctF) th_restrict_eq_from_below))))
    val th_fu_FA_eq_HA =
      MP (AndR th_fu_laws (AndR th_fu_A_in_On th_fu_RFA_eq_RHA))
         (Weak c_funiq
           (inst (lo_class ctA)
             (inst (lo_class ctH)
               (inst (lo_class ctF)
                 (inst (lo_class ctG) th_transfinite_recursion_uniqueness_step)))))
    val th_fu_full_concl = AndR th_fu_RFA_eq_RHA th_fu_FA_eq_HA
    val th_transfinite_recursion_uniqueness =
      close_forall_direct vG
        (close_forall_direct vF
          (close_forall_direct vH (close_forall vA th_fu_full_concl)))
in
val thm_transfinite_recursion_uniqueness_step = th_transfinite_recursion_uniqueness_step;
val thm_transfinite_recursion_uniqueness = th_transfinite_recursion_uniqueness;
end;

(* [WHY] Stated with RecursionLaw (def_recursion_law) and GraphAgree (def_graph_agreement). *)
val thm_transfinite_recursion_uniqueness =
  let
    open GlobVar
    open ThmWithPrf
    open SeqKitBase
    val G = EVar vG and F = EVar vF and H = EVar vH and A = EVar vA
    val on = EInject CHOn
    val old = allE thm_transfinite_recursion_uniqueness [G, F, H, A]
    val (_, rest) = dest_and (#1 (dest_impl (concl old)))
    val hypNew = And (And (fmRecursionLaw (F, G, on)) (fmRecursionLaw (H, G, on))) rest
    val gl = [hypNew]
    val laws = and_elim1_I (hyp gl hypNew)
    val lawF = fwd (unf def_recursion_law_cert [F, G, on]) (and_elim1_I laws)
    val lawH = fwd (unf def_recursion_law_cert [H, G, on]) (and_elim2_I laws)
    val result = use old (andI (andI lawF lawH) (and_elim2_I (hyp gl hypNew)))
  in
    EqSubst.fold_with fold_graph_agree
      (allI vG (allI vF (allI vH (allI vA (impI result)))))
  end;

val thm_transfinite_recursion_uniqueness = Thm.name_theorem "thm_transfinite_recursion_uniqueness" thm_transfinite_recursion_uniqueness;  (* #8220: cited by name *)

val () = List.app (verified_twice "a theorem of recursion_uniqueness.ML is not proved again")
  [thm_transfinite_recursion_uniqueness_step,
   thm_transfinite_recursion_uniqueness];
