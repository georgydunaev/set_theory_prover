(* V is inductive. *)
use "mktd1/library/union_from_tarski.ML";
use "mktd1/library/universal_class_closure.ML";
use "mktd1/library/universe_ordinals.ML";

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_ind_def = EqSubst.expanded_cached def_inductive_class_cert [vX, va]
    val th_emp_sub_omega = inst (lo_class eOmega) thm_emptyset_subclass_all
    val th_emp_set =
      MP (AndR th_emp_sub_omega (OmegaSetAx ()))
         (inst (lo_class eOmega) (inst (lo_class eEmptySet) (HeredityAx vA vB)))
    val th_emp_in_V =
      MP th_emp_set (inst (lo_class eEmptySet) thm_set_in_universal_class)
    (* ---------------------------------------------------------------------- *)
    (* 8. thm_universal_class_inductive: isIndClass(V)                             *)
    (*    0 in V; for a in V: V is pairful (v_universe_lemma_6_pairful) and   *)
    (*    closed under unions (thm_union, thm_union_set_from_tarski), so a u {a} in V *)
    (*    by thm_step1b_succ_in_u. Folded with def_inductive_class.             *)
    (* ---------------------------------------------------------------------- *)
    val th_3_58_v_ind =
      let
        (* forall x, (x in V) -> (U(x) in V) *)
        val e_union_x = EInject (CHUnion ctx)
        val fm_x_in_V = In ctx eSets
        val c_x_V = ctx1 fm_x_in_V
        val th_x_set =
          MP (Ident Fau fm_x_in_V)
             (Weak c_x_V (inst (lo_class ctx) (v_universe_lemma_in_v_to_set ())))
        val th_ux_set = MP th_x_set (Weak c_x_V (inst (lo_class ctx) thm_union_set_from_tarski))
        val th_ux_in_V =
          MP th_ux_set (Weak c_x_V (inst (lo_class e_union_x) thm_set_in_universal_class))
        val th_V_union_closed = close_forall vx th_ux_in_V
        (* forall a, (a in V) -> ((a u {a}) in V) *)
        val fm_a_in_V = In cta eSets
        val c_a_V = ctx1 fm_a_in_V
        val th_hyp =
          AndR (Weak c_a_V (AndR (v_universe_lemma_6_pairful ()) th_V_union_closed))
               (Ident Fau fm_a_in_V)
        val th_succ_in_V =
          MP th_hyp
             (Weak c_a_V (inst (lo_class cta) (inst (lo_class eSets) thm_step1b_succ_in_u)))
      in
        def_to_intro
          (inst (lo_class eSets) th_ind_def)
          (AndR th_emp_in_V (close_forall va th_succ_in_V))
      end
in
val thm_3_58_v_inductive = th_3_58_v_ind;
end;

val thm_3_58_v_inductive = Thm.name_theorem "thm_universal_class_inductive" thm_3_58_v_inductive;  (* #8220: cited by name *)

val () = List.app (verified_twice "a theorem of universal_class_inductive.ML is not proved again")
  [thm_3_58_v_inductive];
