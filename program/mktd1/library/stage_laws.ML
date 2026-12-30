(* The laws of the stages V(A). *)
use "mktd1/theories/power_and_union_members.mktd1";
use "mktd1/theories/union_from_tarski.mktd1";
use "mktd1/library/limit_ordinals.ML";
use "mktd1/theories/empty_set.mktd1";
use "mktd1/theories/class_of_ordinals.mktd1";
use "mktd1/theories/ordinal_successor.mktd1";
use "mktd1/theories/mktd1_reader.ML";

(* [WHY] One law, V(A) = U {P(V(B)) | B in A} for every ordinal A, instead
   of three recursion equations plus the zero/successor/limit split of ordinals. The three
   equations are theorems below (thm_von_neumann_stage_zero, _successor, _limit). *)
fun v_stage_family (V_op: Class.Expression) (A: Variable) (B: Variable) (Y: Variable) : Class.Expression =
  EInject (HC (CpKappa (ClassBound Y (Exis (TyVariable_id (B, TClass))
    (And (In (EVar B) (EVar A)) (Eq (EVar Y) (EInject (CHPower (EInject (CHValOf (V_op, EVar B)))))))))));

val def_v_stage_laws_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_von_neumann_stage_laws",
      params = [vV],
      extra_bound = [vA, vb, vy],
      lhs = fn [V_op] =>
              EInject (HP (TpSymbol ("isVStageSequence", false, [EInject (HLO (VClass V_op))])))
             | _ => raise (excErr "def_von_neumann_stage_laws: arity mismatch"),
      rhs = fn [V_op] => (fn [A, B, Y] =>
          Fora (TyVariable_id (A, TClass))
            (Impl (EInject (HPOrd (EVar A)))
              (Eq (EInject (CHValOf (V_op, EVar A))) (EInject (CHUnion (v_stage_family V_op A B Y)))))
       | _ => raise (excErr "def_von_neumann_stage_laws: extra_bound mismatch"))
       | _ => raise (excErr "def_von_neumann_stage_laws: params mismatch")
    }
  end;
