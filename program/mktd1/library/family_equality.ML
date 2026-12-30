(* Families that are equal, or members of each other, on a class. *)
use "mktd1/library/eq_subst.ML";

(* [WHY] "f and g agree on A", forall x. x in A -> f(x) = g(x), and
   "f is fibrewise in B on A", forall x. x in A -> f(x) in B(x), are defined once here. *)
fun fmFamEqOver (f_t: Class.Expression, g_t: Class.Expression, A_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "FamEqOver",
    false,
    [EInject (HLO (VClass f_t)), EInject (HLO (VClass g_t)), EInject (HLO (VClass A_t))]
  )));

val def_family_equality_over_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_family_equality_over",
      params = [vF, vG, vA],
      extra_bound = [vx],
      lhs = fn [f, g, A] => fmFamEqOver (f, g, A)
             | _ => raise (excErr "def_family_equality_over: arity mismatch"),
      rhs = fn [f, g, A] => (fn [x] =>
          Fora (TyVariable_id (x, TClass))
            (Impl (In (EVar x) A)
                  (Eq (EInject (CHValOf (f, EVar x))) (EInject (CHValOf (g, EVar x)))))
       | _ => raise (excErr "def_family_equality_over: extra_bound mismatch"))
       | _ => raise (excErr "def_family_equality_over: params mismatch")
    }
  end;

fun fold_fam_eq_over (fm: Truth.Expression) : Truth.Expression option =
  case fm of
      EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), body))))) =>
        (case body of
             EInject (HP (TpImpl (EInject (HP (TpIn (EVar v1, A))), eq_fm))) =>
               (case eqParts eq_fm of
                    SOME (EInject (HC (CpSymbol ("ValOf", _, [EInject (HLO (VClass f)), EInject (HLO (VClass (EVar v2)))]))),
                          EInject (HC (CpSymbol ("ValOf", _, [EInject (HLO (VClass g)), EInject (HLO (VClass (EVar v3)))])))) =>
                      let
                        val bad = ref false
                        fun look w = (if w = v then bad := true else (); w)
                        val _ = List.app (fn t => ignore (EqSubst.map_classes_class
                                  (fn EVar w => (ignore (look w); NONE) | _ => NONE) t)) [f, g, A]
                      in
                        if ty = TClass andalso v1 = v andalso v2 = v andalso v3 = v andalso not (!bad)
                        then SOME (fmFamEqOver (f, g, A)) else NONE
                      end
                  | _ => NONE)
           | _ => NONE)
    | _ => NONE;

fun fmFamInOver (f_t: Class.Expression, B_t: Class.Expression, A_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "FamInOver",
    false,
    [EInject (HLO (VClass f_t)), EInject (HLO (VClass B_t)), EInject (HLO (VClass A_t))]
  )));

val def_family_membership_over_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_family_membership_over",
      params = [vF, vG, vA],
      extra_bound = [vx],
      lhs = fn [f, B, A] => fmFamInOver (f, B, A)
             | _ => raise (excErr "def_family_membership_over: arity mismatch"),
      rhs = fn [f, B, A] => (fn [x] =>
          Fora (TyVariable_id (x, TClass))
            (Impl (In (EVar x) A)
                  (In (EInject (CHValOf (f, EVar x))) (EInject (CHValOf (B, EVar x)))))
       | _ => raise (excErr "def_family_membership_over: extra_bound mismatch"))
       | _ => raise (excErr "def_family_membership_over: params mismatch")
    }
  end;

(* [WHY] The unqualified predicates say that both families have the same domain and compare the values on
   Dom(F) n Dom(G), so that neither argument is preferred (decision mktd1/family-domains). *)
fun fmFamEq (f, g) =
  EInject (HP (TpSymbol ("FamEq", false, [EInject (HLO (VClass f)), EInject (HLO (VClass g))])));

fun fmFamIn (f, g) =
  EInject (HP (TpSymbol ("FamIn", false, [EInject (HLO (VClass f)), EInject (HLO (VClass g))])));

local
  fun on_common_domain name head over =
    PedestalDefinitions.new_pred_definition {
      name = name, params = [GlobVar.vF, GlobVar.vG], extra_bound = [],
      lhs = fn [f,g] => head (f,g) | _ => raise (excErr (name ^ ": params")),
      rhs = fn [f,g] => (fn [] =>
                 And (Eq (CDom f) (CDom g)) (over (f,g,EInject (CHBinInter (CDom f,CDom g)))) | _ => raise (excErr (name ^ ": bound")))
             | _ => raise (excErr (name ^ ": params"))
    }
in
  val def_family_equality_cert = on_common_domain "def_family_equality" fmFamEq fmFamEqOver;
  val def_family_membership_cert = on_common_domain "def_family_membership" fmFamIn fmFamInOver;
end;
