(* omega is inductive, and the least such class. *)
use "mktd1/library/eq_subst.ML";
use "mktd1/library/checked_twice.ML";

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    (* ---------------------------------------------------------------------- *)
    (* 2. thm_omega_inductive: isIndClass(omega)                                  *)
    (*    and leastness lemma: forall Q, isIndClass(Q) -> (omega c= Q)               *)
    (* ---------------------------------------------------------------------- *)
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
    val th_3_59_omega_ind =
      def_to_intro
        (inst (lo_class eOmega) th_ind_def)
        (AndR th_emp_in_omega th_fa_a_omega_succ)
    (* Helper: [isIndClass(Q)] |- omega c= Q *)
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
in
val thm_3_59_omega_inductive = th_3_59_omega_ind;
end;

val thm_3_59_omega_inductive = Thm.name_theorem "thm_omega_inductive" thm_3_59_omega_inductive;  (* #8220: cited by name *)

val () = List.app (verified_twice "a theorem of omega_inductive.ML is not proved again")
  [thm_3_59_omega_inductive];
