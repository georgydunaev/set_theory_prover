(* omega is transitive, an ordinal and a member of ON. *)
use "mktd1/library/eq_subst.ML";
use "mktd1/library/checked_twice.ML";
use "mktd1/theories/empty_set.mktd1";
use "mktd1/theories/class_of_ordinals.mktd1";
use "mktd1/theories/ordinal_successor.mktd1";
use "mktd1/theories/mktd1_reader.ML";

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_ind_def = EqSubst.expanded_cached def_inductive_class_cert [vX, va]
    val th_omega_def = Thm.PedestalDef def_omega_cert [vx, vQ]
    val fm_Q_ind = EInject (HPInd ctQ)
    val c_Q_ind = ctx1 fm_Q_ind
    val th_Q_ind_unf =
      def_to_elim (Weak c_Q_ind (inst (lo_class ctQ) th_ind_def)) (Ident Fau fm_Q_ind)
    val th_Q_emp = and_elim1_I th_Q_ind_unf
    val th_fa_Q_emp = close_forall vQ th_Q_emp
    val th_emp_in_omega =
      def_to_intro (inst (lo_class eEmptySet) th_omega_def) th_fa_Q_emp
    val e_sng_a = EInject (CHSingleton cta)
    val e_succ_a = EInject (CHBinUnion (cta, e_sng_a))
    val fm_a_in_omega = In cta eOmega
    val c_a_omega = ctx1 fm_a_in_omega
    val c_Q_a_omega = Ctx_EQuote (XCtx_of_formulas [fm_Q_ind, fm_a_in_omega])
    val th_Qa_Q_ind = InCtx c_a_omega (Ident Fau fm_Q_ind)
    val th_Qa_a_omega = Weak c_Q_ind (Ident Fau fm_a_in_omega)
    val th_Qa_a_omega_unf =
      def_to_elim (Weak c_Q_a_omega (inst (lo_class cta) th_omega_def)) th_Qa_a_omega
    val th_Qa_a_in_Q = MP th_Qa_Q_ind (inst (lo_class ctQ) th_Qa_a_omega_unf)
    val th_Qa_Q_ind_unf =
      def_to_elim (Weak c_Q_a_omega (inst (lo_class ctQ) th_ind_def)) th_Qa_Q_ind
    val th_Qa_succ_in_Q =
      MP th_Qa_a_in_Q (inst (lo_class cta) (and_elim2_I th_Qa_Q_ind_unf))
    val th_a_omega_fa_Q = close_forall vQ th_Qa_succ_in_Q
    val th_a_omega_succ_in_omega =
      def_to_intro (Weak c_a_omega (inst (lo_class e_succ_a) th_omega_def)) th_a_omega_fa_Q
    val th_fa_a_omega_succ = close_forall va th_a_omega_succ_in_omega
    val fm_x_in_omega = In ctx eOmega
    val c_x_omega_Q = Ctx_EQuote (XCtx_of_formulas [fm_x_in_omega, fm_Q_ind])
    val th_xoQ_x_omega = InCtx c_Q_ind (Ident Fau fm_x_in_omega)
    val th_xoQ_Q_ind = Weak (ctx1 fm_x_in_omega) (Ident Fau fm_Q_ind)
    val th_xoQ_x_unf =
      def_to_elim (Weak c_x_omega_Q (inst (lo_class ctx) th_omega_def)) th_xoQ_x_omega
    val th_xoQ_x_in_Q = MP th_xoQ_Q_ind (inst (lo_class ctQ) th_xoQ_x_unf)
    val th_Q_ind_omega_sub_Q =
      def_to_intro
        (Weak c_Q_ind (inst (lo_class ctQ) (inst (lo_class eOmega) (Thm.SubDef vP vX vx))))
        (close_forall vx th_xoQ_x_in_Q)
    (* ---------------------------------------------------------------------- *)
    (* 3. thm_omega_transitive (isTransClass(omega)),                                *)
    (*    thm_omega_ordinal (isOrdClass(omega)), and                              *)
    (*    thm_omega_in_ordinals (omega in ON)                               *)
    (*    Proved by Peano induction on                                        *)
    (*      T3 = { u : Class | (u in omega) /\ ((u c= omega) /\ isOrdClass(u)) }     *)
    (*    which simultaneously establishes a c= omega and isOrdClass(a) for all      *)
    (*    a in omega without needing any union-set axiom!                     *)
    (* ---------------------------------------------------------------------- *)
    val th_emp_sub_omega = inst (lo_class eOmega) (Mktd1Reader.theorem "thm_empty_set_is_subclass")
    val th_emp_set =
      MP (AndR th_emp_sub_omega (OmegaSetAx ()))
         (inst (lo_class eOmega) (inst (lo_class eEmptySet) (HeredityAx vA vB)))
    val fm_u_T3_body =
      And (In ctu eOmega) (And (Sub ctu eOmega) (EInject (HPOrd ctu)))
    val b_T3 = (ClassBound vu fm_u_T3_body)
    val eT3 = CKappa (b_T3)
    val th_u_in_T3_iff = close_forall_direct vu (ComprIff b_T3)
    val th_emp_in_T3 =
      def_to_intro
        (inst (lo_class eEmptySet) th_u_in_T3_iff)
        (AndR th_emp_set (AndR th_emp_in_omega (AndR th_emp_sub_omega (Mktd1Reader.theorem "lem_empty_set_is_ordinal"))))
    val fm_a_in_T3 = In cta eT3
    val c_a_T3 = ctx1 fm_a_in_T3
    val th_aT3_unf =
      and_elim2_I
        (def_to_elim (Weak c_a_T3 (inst (lo_class cta) th_u_in_T3_iff)) (Ident Fau fm_a_in_T3))
    val th_aT3_in_omega = and_elim1_I th_aT3_unf
    val th_aT3_rest = and_elim2_I th_aT3_unf
    val th_aT3_sub_omega = and_elim1_I th_aT3_rest
    val th_aT3_ord = and_elim2_I th_aT3_rest
    val th_aT3_succ_in_omega =
      MP th_aT3_in_omega (Weak c_a_T3 (inst (lo_class cta) th_fa_a_omega_succ))
    val th_aT3_succ_set = in_to_set e_succ_a eOmega th_aT3_succ_in_omega
    val th_aT3_succ_ord =
      MP th_aT3_ord (Weak c_a_T3 (inst (lo_class cta) (Mktd1Reader.theorem "lem_successor_of_ordinal_is_ordinal")))
    (* Show (a u {a}) c= omega in c_a_T3:
       for any x in (a u {a}), either x in a (hence x in omega by a c= omega)
       or x in {a} (hence x = a, so x in omega by LeftInSound and a in omega). *)
    val fm_x_in_a = In ctx cta
    val fm_x_in_sng_a = In ctx e_sng_a
    val fm_x_in_succ_a = In ctx e_succ_a
    val b_bu_a = (ClassBound vx (Or fm_x_in_a fm_x_in_sng_a))
    val eK_bu_a = CKappa (b_bu_a)
    val th_bu_a_def =
      inst (lo_class e_sng_a) (inst (lo_class cta) (Thm.BinUnionDef vA vB vx))
    val th_lis_bu_a =
      inst (lo_class eK_bu_a) (inst (lo_class e_succ_a) (LeftInSound vX vY vz))
    val th_x_in_succ_a_iff_k = inst (lo_class ctx) (MP th_bu_a_def th_lis_bu_a)
    val th_x_in_k_bu_a_iff = ComprIff b_bu_a
    val b_sng_a = (ClassBound vx (Eq ctx cta))
    val eK_sng_a = CKappa (b_sng_a)
    val th_sng_a_def = inst (lo_class cta) (Thm.SingletonSetDef va vx)
    val th_lis_sng_a =
      inst (lo_class eK_sng_a) (inst (lo_class e_sng_a) (LeftInSound vX vY vz))
    val th_x_in_sng_a_iff_k = inst (lo_class ctx) (MP th_sng_a_def th_lis_sng_a)
    val th_x_in_k_sng_a_iff = ComprIff b_sng_a
    val c_xsucc_T3 = Ctx_EQuote (XCtx_of_formulas [fm_x_in_succ_a, fm_a_in_T3])
    val th_xsT3_in_succ = InCtx c_a_T3 (Ident Fau fm_x_in_succ_a)
    val th_xsT3_in_k =
      def_to_elim (Weak c_xsucc_T3 th_x_in_succ_a_iff_k) th_xsT3_in_succ
    val th_xsT3_or =
      and_elim2_I (def_to_elim (Weak c_xsucc_T3 th_x_in_k_bu_a_iff) th_xsT3_in_k)
    (* Branch 1: [x in a, x in (a u {a}), a in T3] |- x in omega *)
    val c_b1_T3 = Ctx_EQuote (XCtx_of_formulas [fm_x_in_a, fm_x_in_succ_a, fm_a_in_T3])
    val th_b1_x_in_a = InCtx c_xsucc_T3 (Ident Fau fm_x_in_a)
    val th_b1_a_sub_unf =
      def_to_elim
        (Weak c_b1_T3 (inst (lo_class eOmega) (inst (lo_class cta) (Thm.SubDef vP vQ vx))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_x_in_a, fm_x_in_succ_a])) th_aT3_sub_omega)
    val th_b1_x_in_omega = MP th_b1_x_in_a (inst (lo_class ctx) th_b1_a_sub_unf)
    (* Branch 2: [x in {a}, x in (a u {a}), a in T3] |- x in omega *)
    val c_b2_T3 = Ctx_EQuote (XCtx_of_formulas [fm_x_in_sng_a, fm_x_in_succ_a, fm_a_in_T3])
    val th_b2_x_in_sng = InCtx c_xsucc_T3 (Ident Fau fm_x_in_sng_a)
    val th_b2_in_k =
      def_to_elim (Weak c_b2_T3 th_x_in_sng_a_iff_k) th_b2_x_in_sng
    val th_b2_x_eq_a =
      and_elim2_I (def_to_elim (Weak c_b2_T3 th_x_in_k_sng_a_iff) th_b2_in_k)
    val th_ris_x_a =
      inst (lo_class cta) (inst (lo_class ctx) (RightInSound vP vQ vX))
    val th_b2_fa_X = MP th_b2_x_eq_a (Weak c_b2_T3 th_ris_x_a)
    val th_b2_a_in_omega =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_x_in_sng_a, fm_x_in_succ_a])) th_aT3_in_omega
    val th_b2_x_in_omega =
      def_to_intro (inst (lo_class eOmega) th_b2_fa_X) th_b2_a_in_omega
    val th_xsT3_x_in_omega =
      MP th_xsT3_or (ImplR (OrL th_b1_x_in_omega th_b2_x_in_omega))
    val th_aT3_succ_sub_omega =
      def_to_intro
        (Weak c_a_T3 (inst (lo_class eOmega) (inst (lo_class e_succ_a) (Thm.SubDef vP vQ vx))))
        (close_forall vx th_xsT3_x_in_omega)
    val th_aT3_succ_in_T3 =
      def_to_intro
        (Weak c_a_T3 (inst (lo_class e_succ_a) th_u_in_T3_iff))
        (AndR th_aT3_succ_set
          (AndR th_aT3_succ_in_omega (AndR th_aT3_succ_sub_omega th_aT3_succ_ord)))
    val th_T3_ind =
      def_to_intro
        (inst (lo_class eT3) th_ind_def)
        (AndR th_emp_in_T3 (close_forall va th_aT3_succ_in_T3))
    val th_omega_sub_T3 =
      MP th_T3_ind (inst (lo_class eT3) (close_forall vQ th_Q_ind_omega_sub_Q))
    val th_omega_sub_T3_unf =
      def_to_elim
        (inst (lo_class eT3) (inst (lo_class eOmega) (Thm.SubDef vP vQ va)))
        th_omega_sub_T3
    (* Conclude isTransClass(omega): for all a in omega, a in T3, hence a c= omega *)
    val th_a_omega_in_T3 =
      MP (Ident Fau fm_a_in_omega)
         (Weak c_a_omega (inst (lo_class cta) th_omega_sub_T3_unf))
    val th_a_omega_T3_unf =
      and_elim2_I
        (and_elim2_I
          (def_to_elim (Weak c_a_omega (inst (lo_class cta) th_u_in_T3_iff)) th_a_omega_in_T3))
    val th_a_omega_sub_omega = and_elim1_I th_a_omega_T3_unf
    val th_a_omega_ord = and_elim2_I th_a_omega_T3_unf
    val th_3_61_omega_tr =
      def_to_intro
        (inst (lo_class eOmega) (Thm.TransDef vA va))
        (close_forall va th_a_omega_sub_omega)
    (* thm_omega_ordinal: isOrdClass(omega)
       Every a in omega is in T3, hence isOrdClass(a), hence isTransClass(a)! *)
    val th_a_omega_tr =
      and_elim1_I
        (def_to_elim (Weak c_a_omega (inst (lo_class cta) (Thm.OrdDef vA vb))) th_a_omega_ord)
    val th_3_62_omega_ord =
      def_to_intro
        (inst (lo_class eOmega) (Thm.OrdDef vA va))
        (AndR th_3_61_omega_tr (close_forall va th_a_omega_tr))
    (* thm_omega_in_ordinals: omega in ON *)
    val th_3_63_omega_in_on =
      MP (AndR (OmegaSetAx ()) th_3_62_omega_ord)
         (inst (lo_class eOmega) (Mktd1Reader.theorem "lem_set_ordinal_in_ordinals"))
in
val thm_3_61_omega_transitive = th_3_61_omega_tr;
val thm_3_62_omega_ordinal = th_3_62_omega_ord;
val thm_3_63_omega_in_on = th_3_63_omega_in_on;
end;

val thm_3_63_omega_in_on = Thm.name_theorem "thm_omega_in_ordinals" thm_3_63_omega_in_on;  (* #8220: cited by name *)
val thm_3_62_omega_ordinal = Thm.name_theorem "thm_omega_ordinal" thm_3_62_omega_ordinal;  (* #8220: cited by name *)
val thm_3_61_omega_transitive = Thm.name_theorem "thm_omega_transitive" thm_3_61_omega_transitive;  (* #8220: cited by name *)

val () = List.app (verified_twice "a theorem of omega_ordinal.ML is not proved again")
  [thm_3_61_omega_transitive,
   thm_3_62_omega_ordinal,
   thm_3_63_omega_in_on];
