(* A member is a set, and each set is a member of V. *)
use "mktd1/library/def_generators.ML";

local
    open GlobVar
    open DefGen.SequentSteps
    (* ---------------------------------------------------------------------- *)
    (* 1. Empty Set Lemmas: ~(x in emptyset), emptyset c= X,                  *)
    (*    (X c= emptyset) -> (X = emptyset), and (emptyset ordinal)           *)
    (* ---------------------------------------------------------------------- *)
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
    val th_fa_not_in_emp = close_forall_direct vx (NegR th_ctx_in_emp_to_bot)
    fun ex_falso_from_in_emptyset (t: Class.Expression) (th_in_emp: Thm) (target_fm: Truth.Expression) : Thm =
      let
        val c = ctx_of th_in_emp
        val th_to_bot = Weak c (inst (lo_class t) th_fa_in_emp_to_bot)
        val th_bot = MP th_in_emp th_to_bot
      in
        MP th_bot (A11 c target_fm)
      end
    val th_ctx_in_emp_to_in_X =
      ex_falso_from_in_emptyset ctx (Ident Fau fm_x_in_emp) (In ctx ctX)
    val th_fa_x_emp_to_X = close_forall vx th_ctx_in_emp_to_in_X
    val th_sub_emp_X_def =
      inst (lo_class ctX) (inst (lo_class eEmptySet) (Thm.SubDef vA vB vx))
    val th_emp_sub_X = def_to_intro th_sub_emp_X_def th_fa_x_emp_to_X
    val th_fa_emp_sub_X = close_forall_direct vX th_emp_sub_X
    val fm_X_sub_emp = Sub ctX eEmptySet
    val c_X_sub_emp = ctx1 fm_X_sub_emp
    val th_X_and_emp_sub =
      AndR (Ident Fau fm_X_sub_emp) (Weak c_X_sub_emp th_emp_sub_X)
    val th_eq_X_emp_def =
      inst (lo_class eEmptySet) (inst (lo_class ctX) (Thm.EqDef vA vB))
    val th_ctx_X_eq_emp =
      def_to_intro (Weak c_X_sub_emp th_eq_X_emp_def) th_X_and_emp_sub
    val th_fa_sub_emp_to_eq = close_forall vX th_ctx_X_eq_emp
    val fm_B_in_emp = In ctB eEmptySet
    val th_ctx_B_in_emp_to_sub =
      ex_falso_from_in_emptyset ctB (Ident Fau fm_B_in_emp) (Sub ctB eEmptySet)
    val th_fa_B_in_emp_to_sub = close_forall vB th_ctx_B_in_emp_to_sub
    val th_emp_trans =
      def_to_intro (inst (lo_class eEmptySet) (Thm.TransDef vA vB)) th_fa_B_in_emp_to_sub
    val th_ctx_B_in_emp_to_trans =
      ex_falso_from_in_emptyset ctB (Ident Fau fm_B_in_emp) (EInject (HPTrans ctB))
    val th_fa_B_in_emp_to_trans = close_forall vB th_ctx_B_in_emp_to_trans
    val th_emp_ord =
      def_to_intro
        (inst (lo_class eEmptySet) (Thm.OrdDef vA vB))
        (AndR th_emp_trans th_fa_B_in_emp_to_trans)
    (* ---------------------------------------------------------------------- *)
    (* 2. General Membership-to-Sethood & Class of Ordinals (ON) Lemmas       *)
    (* ---------------------------------------------------------------------- *)
    val fm_X_in_Y = In ctX ctY
    val c_X_in_Y = ctx1 fm_X_in_Y
    val th_ex_Y = ExisR (Fm_EQuote fm_X_in_Y) (lo_class ctY) vY (Ident Fau fm_X_in_Y)
    val th_ctx_X_in_Y_to_set =
      def_to_intro (Weak c_X_in_Y (inst (lo_class ctX) (Thm.SetDef vX vY))) th_ex_Y
    val th_fa_in_imp_set =
      close_forall_direct vX (close_forall vY th_ctx_X_in_Y_to_set)
    fun in_to_set (t: Class.Expression) (w: Class.Expression) (th_t_in_w: Thm) : Thm =
      let
        val c = ctx_of th_t_in_w
        val th_imp = Weak c (inst (lo_class w) (inst (lo_class t) th_fa_in_imp_set))
      in
        MP th_t_in_w th_imp
      end
in
val thm_in_imp_set = th_fa_in_imp_set;
end;

val thm_in_imp_set = DefGen.verify "lem_member_is_set" thm_in_imp_set;

(* G |- t in w   ==>   G |- t set *)
fun in_to_set (t: Class.Expression) (w: Class.Expression) (th_t_in_w: Thm) : Thm =
  MP th_t_in_w (Weak (ctx_of th_t_in_w) (DefGen.inst_all thm_in_imp_set [t, w]));

local
    open GlobVar
    open DefGen.SequentSteps
    (* 0. Characterization of V: forall (x:Class), ((x in V) -> (x set)) and forall (x:Class), ((x set) -> (x in V)) *)
    val b_top = (ClassBound vx Top)
    val kappa_top = CKappa (b_top)
    val th_v_def = Thm.PedestalDef def_universal_class_cert [vx]
    val th_lis_1 = inst (lo_class eSets) (LeftInSound vX vY (vz))
    val th_lis_2 = inst (lo_class kappa_top) th_lis_1
    val th_forall_z_iff = MP th_v_def th_lis_2
    val th_x_in_v_iff_kappa = inst (lo_class ctx) th_forall_z_iff
    val th_x_in_kappa_iff = ComprIff b_top
    val fm_x_in_v = In ctx eSets
    val fm_x_set = Set ctx
    val c_x_in_v = ctx1 fm_x_in_v
    val c_x_set = ctx1 fm_x_set
    val s1 = def_to_elim (Weak c_x_in_v th_x_in_v_iff_kappa) (Ident Fau fm_x_in_v)
    val s2 = def_to_elim (Weak c_x_in_v th_x_in_kappa_iff) s1
    val s3 = and_elim1_I s2
    val th_in_v_to_set = ForaR (Fm_EQuote (Impl fm_x_in_v fm_x_set)) vx vx TClass (ImplR s3)
    val s4 = AndR (Ident Fau fm_x_set) (Weak c_x_set (A13 ectx))
    val s5 = def_to_intro (Weak c_x_set th_x_in_kappa_iff) s4
    val s6 = def_to_intro (Weak c_x_set th_x_in_v_iff_kappa) s5
    val th_set_to_in_v = ForaR (Fm_EQuote (Impl fm_x_set fm_x_in_v)) vx vx TClass (ImplR s6)
    fun in_v_to_set_at (t: Class.Expression) : Thm = inst (lo_class t) th_in_v_to_set
    fun set_to_in_v_at (t: Class.Expression) : Thm = inst (lo_class t) th_set_to_in_v
in
val v_universe_lemma_in_v_to_set = fn () => th_in_v_to_set;
val v_universe_lemma_set_to_in_v = fn () => th_set_to_in_v;
end;

(* [WHY] #8448: every set is a member of V, proved once and cited; the helpers that proved it
   again by unfolding def_universal_class cite it. *)
val thm_set_in_universal_class =
  DefGen.verify "thm_set_in_universal_class" (v_universe_lemma_set_to_in_v ());
