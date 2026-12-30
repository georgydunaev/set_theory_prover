(* F maps A into U. *)
use "mktd1/library/eq_subst.ML";

(* [WHY] "F maps A into U", forall x. x in A -> F(x) in U, was written out
   in the theorems on universes and von Neumann stages (thm_von_neumann_stage_sub_universe,
   thm_universe_sub_von_neumann_stage, thm_universe_eq_von_neumann_stage_inter_on), with the
   bound variable B or x. It is defined once here; the statements are restated below. *)
fun fmMapsInto (F_t: Class.Expression, A_t: Class.Expression, U_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "MapsInto",
    false,
    [EInject (HLO (VClass F_t)), EInject (HLO (VClass A_t)), EInject (HLO (VClass U_t))]
  )));

val def_maps_into_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_maps_into",
      params = [vF, vA, vU],
      extra_bound = [vx],
      lhs = fn [F, A, U] => fmMapsInto (F, A, U)
             | _ => raise (excErr "def_maps_into: arity mismatch"),
      rhs = fn [F, A, U] => (fn [x] =>
          Fora (TyVariable_id (x, TClass))
            (Impl (In (EVar x) A) (In (EInject (CHValOf (F, EVar x))) U))
       | _ => raise (excErr "def_maps_into: extra_bound mismatch"))
       | _ => raise (excErr "def_maps_into: params mismatch")
    }
  end;

(* forall v. v in A -> F(v) in U   ~>   MapsInto(F, A, U)   (v not in F, A, U) *)
fun fold_maps_into (fm: Truth.Expression) : Truth.Expression option =
  case fm of
      EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), body))))) =>
        (case body of
             EInject (HP (TpImpl (EInject (HP (TpIn (EVar v1, A))),
                                  EInject (HP (TpIn (EInject (HC (CpSymbol ("ValOf", _, [EInject (HLO (VClass F)), EInject (HLO (VClass (EVar v2)))]))), U)))))) =>
               let
                 val bad = ref false
                 fun look w = (if w = v then bad := true else (); w)
                 val _ = List.app (fn t => ignore (EqSubst.map_classes_class
                           (fn EVar w => (ignore (look w); NONE) | _ => NONE) t)) [F, A, U]
               in
                 if ty = TClass andalso v1 = v andalso v2 = v andalso not (!bad)
                 then SOME (fmMapsInto (F, A, U)) else NONE
               end
           | _ => NONE)
    | _ => NONE;
