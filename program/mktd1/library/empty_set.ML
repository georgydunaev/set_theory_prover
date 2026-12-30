(* The empty set has no member, is included in each class and is an ordinal. *)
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
in
val thm_not_in_emptyset = th_fa_not_in_emp;
val thm_emptyset_subclass_all = th_fa_emp_sub_X;
val thm_subclass_emptyset_to_eq_emptyset = th_fa_sub_emp_to_eq;
val thm_emptyset_is_ordinal = th_emp_ord;
end;

(* named for later proofs, as in class_equality.ML *)
val thm_not_in_emptyset = DefGen.verify "lem_empty_set_has_no_member" thm_not_in_emptyset;

val thm_subclass_emptyset_to_eq_emptyset = DefGen.verify "lem_subclass_of_empty_set_is_empty" thm_subclass_emptyset_to_eq_emptyset;
val thm_emptyset_is_ordinal = DefGen.verify "lem_empty_set_is_ordinal" thm_emptyset_is_ordinal;
val thm_emptyset_subclass_all = Thm.name_theorem "thm_empty_set_is_subclass" thm_emptyset_subclass_all;  (* #8220: cited by name *)

val () = List.app (fn (name, th) => DefGen.cite_as name th)
  [("thm_not_in_emptyset", thm_not_in_emptyset),
   ("thm_emptyset_is_ordinal", thm_emptyset_is_ordinal)];
