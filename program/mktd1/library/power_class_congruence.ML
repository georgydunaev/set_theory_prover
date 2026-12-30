(* Equal classes have equal power classes. *)
use "mktd1/library/checked_twice.ML";
use "mktd1/library/power_and_union_members.ML";

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    (* 4c. Powerclass Congruence:
           forall P Q, (P = Q) -> (Pow(P) = Pow(Q)) *)
    val ePowP = EInject (CHPower ctP)
    val ePowQ = EInject (CHPower ctQ)
    val fm_P_eq_Q = Eq ctP ctQ
    val c_PeqQ = ctx1 fm_P_eq_Q
    val th_PeqQ_id = Ident Fau fm_P_eq_Q
    val th_PeqQ_unf =
      def_to_elim
        (Weak c_PeqQ (inst (lo_class ctQ) (inst (lo_class ctP) (Thm.EqDef vA vB))))
        th_PeqQ_id
    val th_P_sub_Q = and_elim1_I th_PeqQ_unf
    val th_Q_sub_P = and_elim2_I th_PeqQ_unf
    (* Subclass transitivity helper: [a c= b, b c= c] |- a c= c *)
    fun sub_trans_in_ctx (fs_cur: Truth.Expression list)
                         (t1: Class.Expression)
                         (t2: Class.Expression)
                         (t3: Class.Expression)
                         (th_12: Thm)
                         (th_23: Thm) : Thm =
      let
        val c_cur = Ctx_EQuote (XCtx_of_formulas fs_cur)
        val fm_a_in_t1 = In cta t1
        val c_a = Ctx_EQuote (XCtx_of_formulas (fm_a_in_t1 :: fs_cur))
        val th_a_t1 = InCtx c_cur (Ident Fau fm_a_in_t1)
        val th_12_unf =
          def_to_elim
            (Weak c_a (inst (lo_class t2) (inst (lo_class t1) (Thm.SubDef vX vY va))))
            (Weak (ctx1 fm_a_in_t1) th_12)
        val th_23_unf =
          def_to_elim
            (Weak c_a (inst (lo_class t3) (inst (lo_class t2) (Thm.SubDef vX vY va))))
            (Weak (ctx1 fm_a_in_t1) th_23)
        val th_a_t2 = MP th_a_t1 (inst (lo_class cta) th_12_unf)
        val th_a_t3 = MP th_a_t2 (inst (lo_class cta) th_23_unf)
      in
        def_to_intro
          (Weak c_cur (inst (lo_class t3) (inst (lo_class t1) (Thm.SubDef vX vY va))))
          (close_forall va th_a_t3)
      end
    (* Pow(P) c= Pow(Q) *)
    val fm_x_in_PowP = In ctx ePowP
    val c_xPowP = Ctx_EQuote (XCtx_of_formulas [fm_x_in_PowP, fm_P_eq_Q])
    val th_xpu_in = InCtx c_PeqQ (Ident Fau fm_x_in_PowP)
    val th_xpu_unf =
      def_to_elim
        (Weak c_xPowP (inst (lo_class ctx) (inst (lo_class ctP) thm_in_power_iff)))
        th_xpu_in
    val th_xpu_set = and_elim1_I th_xpu_unf
    val th_xpu_sub_P = and_elim2_I th_xpu_unf
    val th_xpu_sub_Q =
      sub_trans_in_ctx [fm_x_in_PowP, fm_P_eq_Q] ctx ctP ctQ
        th_xpu_sub_P (Weak (ctx1 fm_x_in_PowP) th_P_sub_Q)
    val th_xpu_in_PowQ =
      def_to_intro
        (Weak c_xPowP (inst (lo_class ctx) (inst (lo_class ctQ) thm_in_power_iff)))
        (AndR th_xpu_set th_xpu_sub_Q)
    val th_PowP_sub_PowQ =
      def_to_intro
        (Weak c_PeqQ (inst (lo_class ePowQ) (inst (lo_class ePowP) (Thm.SubDef vX vY vx))))
        (close_forall vx th_xpu_in_PowQ)
    (* Pow(Q) c= Pow(P) *)
    val fm_x_in_PowQ = In ctx ePowQ
    val c_xPowQ = Ctx_EQuote (XCtx_of_formulas [fm_x_in_PowQ, fm_P_eq_Q])
    val th_xpv_in = InCtx c_PeqQ (Ident Fau fm_x_in_PowQ)
    val th_xpv_unf =
      def_to_elim
        (Weak c_xPowQ (inst (lo_class ctx) (inst (lo_class ctQ) thm_in_power_iff)))
        th_xpv_in
    val th_xpv_set = and_elim1_I th_xpv_unf
    val th_xpv_sub_Q = and_elim2_I th_xpv_unf
    val th_xpv_sub_P =
      sub_trans_in_ctx [fm_x_in_PowQ, fm_P_eq_Q] ctx ctQ ctP
        th_xpv_sub_Q (Weak (ctx1 fm_x_in_PowQ) th_Q_sub_P)
    val th_xpv_in_PowP =
      def_to_intro
        (Weak c_xPowQ (inst (lo_class ctx) (inst (lo_class ctP) thm_in_power_iff)))
        (AndR th_xpv_set th_xpv_sub_P)
    val th_PowQ_sub_PowP =
      def_to_intro
        (Weak c_PeqQ (inst (lo_class ePowP) (inst (lo_class ePowQ) (Thm.SubDef vX vY vx))))
        (close_forall vx th_xpv_in_PowP)
    val th_PowP_eq_PowQ =
      def_to_intro
        (Weak c_PeqQ (inst (lo_class ePowQ) (inst (lo_class ePowP) (Thm.EqDef vA vB))))
        (AndR th_PowP_sub_PowQ th_PowQ_sub_PowP)
    val th_power_cong =
      close_forall_direct vP (close_forall vQ th_PowP_eq_PowQ)
in
val thm_power_cong = th_power_cong;
end;

val () = List.app (verified_twice "a theorem of power_class_congruence.ML is not proved again")
  [thm_power_cong];
