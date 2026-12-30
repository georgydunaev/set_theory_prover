(* The stages V(A) by recursion on the ordinals. *)
use "mktd1/library/empty_set.ML";
use "mktd1/library/family_equality.ML";
use "mktd1/library/power_class_congruence.ML";

fun eVonNeumannStepG (f_t: Class.Expression) : Class.Expression =
  EInject (HC (CpSymbol (
    "VonNeumannStepG",
    false,
    [EInject (HLO (VClass f_t))]
  )));

val def_von_neumann_step_g_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    PedestalDefinitions.new_class_definition {
      name = "def_von_neumann_step_generator",
      params = [vF],
      extra_bound = [vy, vb],
      lhs = fn [f_fn] => eVonNeumannStepG f_fn
             | _ => raise (excErr "def_von_neumann_step_generator: arity mismatch"),
      rhs = fn [f_fn] => (fn [Y, B] =>
        let
          val eY = EVar Y
          val eB = EVar B
          val eDomf = EInject (CHDom f_fn)
          val ePowVal = EInject (CHPower (EInject (CHValOf (f_fn, eB))))
        in
          EInject (CHUnion (
            EInject (HC (CpKappa (ClassBound Y (Exis (TyVariable_id (B, TClass))
                (And (In eB eDomf) (Eq eY ePowVal))))))
          ))
        end
       | _ => raise (excErr "def_von_neumann_step_generator: extra_bound mismatch"))
       | _ => raise (excErr "def_von_neumann_step_generator: params mismatch")
    }
  end;
