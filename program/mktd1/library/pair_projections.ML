(* Projections of a tagged pair. *)
use "mktd1/library/numerals.ML";

(* Selecting all payloads marked with s works for any input class L. *)
local
  open GlobVar
  fun tagged_projection (s, l) = EInject (CHSymClass "pr" [s, l])

  fun coordinate name head tag =
    PedestalDefinitions.new_class_definition {
      name = name, params = [vL], extra_bound = [],
      lhs = fn [l] => head l | _ => raise (excErr (name ^ ": params")),
      rhs = fn [l] => (fn [] => tagged_projection (tag, l)
                         | _ => raise (excErr (name ^ ": bound")))
             | _ => raise (excErr (name ^ ": params"))
    }
in
  val def_tagged_projection_cert =
    PedestalDefinitions.new_class_definition {
      name = "def_tagged_projection",
      params = [vs, vL], extra_bound = [vx],
      lhs = fn [s, l] => tagged_projection (s, l)
             | _ => raise (excErr "def_tagged_projection: params"),
      rhs = fn [s, l] => (fn [x] =>
               EInject (HC (CpKappa (ClassBound x (In (tagged_element (EVar x, s)) l))))
               | _ => raise (excErr "def_tagged_projection: bound"))
             | _ => raise (excErr "def_tagged_projection: params")
    };
  val def_pr1_cert = coordinate "def_first_projection" CPr1 (set_numeral 1);
  val def_pr2_cert = coordinate "def_second_projection" CPr2 (set_numeral 2);
end;
