(* Members of a power class and of a union. *)
use "mktd1/library/seq_kit_base.ML";

(* The recursion equations of the hierarchy follow from the single law without induction:
   for ordinals B c= C, V(B) c= V(C), because every P(V(D)) with D in B also occurs for C.
   A class comprehension collects only sets, so the successor and limit equations assume the
   values they collect are sets (Tarski's axiom gives P(x) set for a set x). *)
(* A member of the power class of a is a subclass of a. *)
local
  open GlobVar ThmWithPrf SeqKitBase
  val a = EVar vA
  val x = EVar vx
  val h = In x (EInject (CHPower a))
in
  val thm_power_member_subclass = DefGen.verify "thm_power_member_subclass"
    (allI vA (allI vx (impI (andE2 (fwd (elem def_power_class_cert [a] x) (hyp [h] h))))))
end;

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    (* 3. Power class membership iff:
          forall K x, (x in Pow(K)) <-> ((x set) /\ (x c= K)) *)
    val ePowK = EInject (CHPower ctK)
    val fm_x_sub_K = Sub ctx ctK
    val b_pow = (ClassBound vx fm_x_sub_K)
    val kappa_pow = CKappa (b_pow)
    val th_pow_def = inst (lo_class ctK) (Thm.PowClassDef vK vx)
    val th_lis_pow =
      inst (lo_class kappa_pow)
        (inst (lo_class ePowK) (LeftInSound vX vY vz))
    val th_x_in_pow_iff_kappa = inst (lo_class ctx) (MP th_pow_def th_lis_pow)
    val th_x_in_kappa_pow_iff = ComprIff b_pow
    val fm_x_in_pow = In ctx ePowK
    val fm_x_set_and_sub_K = And (Set ctx) fm_x_sub_K
    val c_in_pow = ctx1 fm_x_in_pow
    val c_set_sub_K = ctx1 fm_x_set_and_sub_K
    val pw_s1 = def_to_elim (Weak c_in_pow th_x_in_pow_iff_kappa) (Ident Fau fm_x_in_pow)
    val th_ctx_pow_to_set_sub = def_to_elim (Weak c_in_pow th_x_in_kappa_pow_iff) pw_s1
    val pw_s2 = def_to_intro (Weak c_set_sub_K th_x_in_kappa_pow_iff) (Ident Fau fm_x_set_and_sub_K)
    val th_ctx_set_sub_to_pow = def_to_intro (Weak c_set_sub_K th_x_in_pow_iff_kappa) pw_s2
    val th_x_in_pow_iff =
      DefGen.iff_intro
        (ImplR th_ctx_pow_to_set_sub)
        (ImplR th_ctx_set_sub_to_pow)
    val th_pow_iff =
      close_forall_direct vK (close_forall_direct vx th_x_in_pow_iff)
    (* 4. General UnaryUnion membership iff:
          forall K w, (w in U(K)) <-> ((w set) /\ exists y, ((y in K) /\ (w in y))) *)
    val eUnionK = EInject (CHUnion ctK)
    val fm_y_in_K = In cty ctK
    val fm_w_in_y = In ctw cty
    val fm_ex_y_K = Exis (TyVariable_id (vy, TClass)) (And fm_y_in_K fm_w_in_y)
    val b_uuk = (ClassBound vw fm_ex_y_K)
    val kappa_uuk = CKappa (b_uuk)
    val th_uuk_def = inst (lo_class ctK) (Thm.UnaryUnionDef vK vw vy)
    val th_lis_uuk =
      inst (lo_class kappa_uuk)
        (inst (lo_class eUnionK) (LeftInSound vX vY vz))
    val th_w_in_uuk_iff_kappa = inst (lo_class ctw) (MP th_uuk_def th_lis_uuk)
    val th_w_in_kappa_uuk_iff = ComprIff b_uuk
    val fm_w_in_uuk = In ctw eUnionK
    val fm_w_set_and_ex_y = And (Set ctw) fm_ex_y_K
    val c_in_uuk = ctx1 fm_w_in_uuk
    val c_set_ex_y = ctx1 fm_w_set_and_ex_y
    val uu_s1 = def_to_elim (Weak c_in_uuk th_w_in_uuk_iff_kappa) (Ident Fau fm_w_in_uuk)
    val th_ctx_uuk_to_set_ex = def_to_elim (Weak c_in_uuk th_w_in_kappa_uuk_iff) uu_s1
    val uu_s2 = def_to_intro (Weak c_set_ex_y th_w_in_kappa_uuk_iff) (Ident Fau fm_w_set_and_ex_y)
    val th_ctx_set_ex_to_uuk = def_to_intro (Weak c_set_ex_y th_w_in_uuk_iff_kappa) uu_s2
    val th_w_in_uuk_iff =
      DefGen.iff_intro
        (ImplR th_ctx_uuk_to_set_ex)
        (ImplR th_ctx_set_ex_to_uuk)
    val th_in_uunion_iff =
      close_forall_direct vK (close_forall_direct vw th_w_in_uuk_iff)
in
val thm_in_power_iff = th_pow_iff;
val thm_in_unary_union_iff = th_in_uunion_iff;
end;

(* [WHY] Not lem_power_class_membership: def_generators_apply.ML gives that name to its own derivation, and a page shows one derivation for a name. *)
val thm_in_power_iff = DefGen.verify "lem_member_of_power_class" thm_in_power_iff;
