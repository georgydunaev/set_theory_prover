(* ON is inductive. *)
use "mktd1/library/eq_subst.ML";
use "mktd1/library/checked_twice.ML";
use "mktd1/library/empty_set.ML";
use "mktd1/library/class_of_ordinals.ML";
use "mktd1/library/ordinal_successor.ML";

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    val th_ind_def = EqSubst.expanded_cached def_inductive_class_cert [vX, va]
    val e_sng_a = EInject (CHSingleton cta)
    val e_succ_a = EInject (CHBinUnion (cta, e_sng_a))
    val th_emp_sub_omega = inst (lo_class eOmega) thm_emptyset_subclass_all
    val th_emp_set =
      MP (AndR th_emp_sub_omega (OmegaSetAx ()))
         (inst (lo_class eOmega) (inst (lo_class eEmptySet) (HeredityAx vA vB)))
    (* ---------------------------------------------------------------------- *)
    (* 4. thm_ordinals_inductive: isIndClass(ON)                                  *)
    (*    Proved without Union-Set Axiom via a u {a} c= Pow(a) for isTransClass(a),     *)
    (*    PowSetAx(a), and HeredityAx!                                        *)
    (* ---------------------------------------------------------------------- *)
    val th_emp_in_On =
      MP (AndR th_emp_set thm_emptyset_is_ordinal)
         (inst (lo_class eEmptySet) thm_set_ord_to_in_on)
    val fm_a_in_On = In cta eOn
    val c_a_On = ctx1 fm_a_in_On
    val th_aOn_id = Ident Fau fm_a_in_On
    val th_aOn_set =
      MP th_aOn_id (Weak c_a_On (inst (lo_class cta) thm_in_on_to_set))
    val th_aOn_ord =
      MP th_aOn_id (Weak c_a_On (inst (lo_class cta) thm_in_on_to_ordinal))
    val th_aOn_succ_ord =
      MP th_aOn_ord (Weak c_a_On (inst (lo_class cta) thm_ord_succ_is_ordinal))
    val th_aOn_tr =
      and_elim1_I
        (def_to_elim (Weak c_a_On (inst (lo_class cta) (Thm.OrdDef vA vb))) th_aOn_ord)
    val e_pow_a = EInject (CHPower cta)
    val th_aOn_succ_sub_pow =
      MP th_aOn_tr (Weak c_a_On (inst (lo_class cta) thm_transitive_successor_sub_power))
    val th_aOn_pow_set = MP th_aOn_set (Weak c_a_On (PowSetAx cta))
    val th_aOn_succ_set =
      MP (AndR th_aOn_succ_sub_pow th_aOn_pow_set)
         (Weak c_a_On (inst (lo_class e_pow_a) (inst (lo_class e_succ_a) (HeredityAx vP vQ))))
    val th_aOn_succ_in_On =
      MP (AndR th_aOn_succ_set th_aOn_succ_ord)
         (Weak c_a_On (inst (lo_class e_succ_a) thm_set_ord_to_in_on))
    val th_3_60_on_ind =
      def_to_intro
        (inst (lo_class eOn) th_ind_def)
        (AndR th_emp_in_On (close_forall va th_aOn_succ_in_On))
in
val thm_3_60_on_inductive = th_3_60_on_ind;
end;

val thm_3_60_on_inductive = Thm.name_theorem "thm_ordinals_inductive" thm_3_60_on_inductive;  (* #8220: cited by name *)

val () = List.app (verified_twice "a theorem of ordinals_inductive.ML is not proved again")
  [thm_3_60_on_inductive];
