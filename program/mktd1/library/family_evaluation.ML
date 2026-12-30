(* The value of a family at an argument where it is defined. *)
use "mktd1/library/conditional_from_comprehension.ML";
use "mktd1/library/class_equality.ML";
use "mktd1/library/checked_twice.ML";

local
    open GlobVar
    open ThmWithPrf
    open DefGen.SequentSteps
    (* 9. thm_family_evaluation:                                          *)
    (*    forall F x, (x in Dom(F)) -> (F(x) = U{s | (x, s) in F}) *)
    (*    x in Dom(F) gives exists s, (x, s) in F (def_big_domain); then the  *)
    (*    conditional in def_value_at_arg takes its THEN branch (derived law). *)
    val th_3_37_fam_eval =
      let
        fun eq_rhs (th: Thm) : Class.Expression =
          case eqParts (thm_to_entry_fm th ()) of
            SOME (_, r) => r
          | NONE => raise Fail "thm_family_evaluation: expected an equation"
        val eDomF = EInject (CHDom ctF)
        val fm_hyp = In ctx eDomF
        val c_h = ctx1 fm_hyp
        val th_x_dom = Ident Fau fm_hyp
        (* Dom(F) = {x | exists b, (x, b) in F} *)
        val th_dom = inst (lo_class ctF) (Thm.PedestalDef def_big_domain_cert [vF, vx, vb])
        val eDomK = eq_rhs th_dom
        val b_dom =
          case eDomK of
            EInject (HC (CpKappa fb)) => fb
          | _ => raise Fail "thm_family_evaluation: Dom(F) definiens is not a class term"
        val th_dom_iff =
          inst (lo_class ctx)
            (MP th_dom (inst (lo_class eDomK) (inst (lo_class eDomF) (LeftInSound vX vY vz))))
        val th_x_K = def_to_elim (Weak c_h th_dom_iff) th_x_dom
        val th_ex_b = and_elim2_I (def_to_elim (Weak c_h (ComprIff b_dom)) th_x_K)
        (* exists b, (x, b) in F  -->  exists s, (x, s) in F *)
        val fm_xb = In (EInject (CHOPair (ctx, ctb))) ctF
        val fm_xs = In (EInject (CHOPair (ctx, EVar vs))) ctF
        val th_b_to_s =
          ImplR (ExisL (Fm_EQuote fm_xb) vb vb TClass
                  (ExisR (Fm_EQuote fm_xs) (lo_class ctb) vs (Ident Fau fm_xb)))
        val th_ex_s = MP th_ex_b (Weak c_h th_b_to_s)
        (* F(x) = CIF exists s ... THEN U{s | ...} ELSE V FI *)
        val th_val = inst (lo_class ctx) (inst (lo_class ctF)
                       (Thm.PedestalDef def_value_at_arg_cert [vF, va, vs]))
        val eValF = EInject (CHValOf (ctF, ctx))
        val (phi, eThen, eElse) =
          case eq_rhs th_val of
            EIf (p, a, b) => (p, a, b)
          | _ => raise Fail "thm_family_evaluation: F(x) definiens is not a conditional"
        val eIf = EIf (phi, eThen, eElse)
        val th_if_then = MP th_ex_s (Weak c_h (CondFromCompr.if_true phi eThen eElse))
        val th_eq =
          MP (AndR (Weak c_h th_val) th_if_then)
             (Weak c_h (inst (lo_class eThen) (inst (lo_class eIf) (inst (lo_class eValF) thm_eq_trans))))
      in
        close_forall_direct vF (close_forall vx th_eq)
      end
in
val thm_3_37_family_eval_when_defined = th_3_37_fam_eval;
end;

val thm_3_37_family_eval_when_defined = Thm.name_theorem "thm_family_evaluation" thm_3_37_family_eval_when_defined;  (* #8220: cited by name *)

val () = List.app (verified_twice "a theorem of family_evaluation.ML is not proved again")
  [thm_3_37_family_eval_when_defined];
