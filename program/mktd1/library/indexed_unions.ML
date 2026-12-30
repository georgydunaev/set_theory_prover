(* Classes closed under indexed unions; from them, closed under unions. *)
use "mktd1/library/class_equality.ML";
use "mktd1/library/members_are_sets.ML";
use "mktd1/theories/power_and_union_members.mktd1";

val def_indexed_union_closed_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_indexed_union_closed",
      params = [vU],
      extra_bound = [vD, vF],
      lhs = fn [U] =>
              EInject (HP (TpSymbol ("isIndexedUnionClosed", false, [EInject (HLO (VClass U))])))
             | _ => raise (excErr "def_indexed_union_closed: arity mismatch"),
      rhs = fn [U] => (fn [I_var, f_var] =>
        let
          val eI = EVar I_var
          val ef = EVar f_var
          val eDomf = EInject (CHDom ef)
          val eImg = EInject (CHImage (ef, eI))
          val fm_hyp =
            And (In eI U)
                (And (EInject (HPClassFunc ef))
                     (And (Sub eI eDomf)
                          (Sub eImg U)))
        in
          Fora (TyVariable_id (I_var, TClass))
            (Fora (TyVariable_id (f_var, TClass))
              (Impl fm_hyp (In (EInject (CHUnion eImg)) U)))
        end
       | _ => raise (excErr "def_indexed_union_closed: extra_bound mismatch"))
       | _ => raise (excErr "def_indexed_union_closed: params mismatch")
    }
  end;
