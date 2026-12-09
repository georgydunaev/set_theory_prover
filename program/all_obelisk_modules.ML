(**
  Master loader for the selected Obelisk ML modules below.
  Run from program/. Successful loading checks compilation and any checks
  executed by these modules; it is not a proof of kernel soundness.
**)

local
  (* [WHY] Derive progress counts from the actual load list so they cannot
     drift when a module is added or removed. Preserve dependency order. *)
  val modules = [
    "libs/unicodedefs.ML",
    "libs/system_names.ML",
    "dependent_syntax.ML",
    "dependent_lexer.ML",
    "dependent_parser.ML",
    "dependent_eval.ML",
    "dependent_typechecker.ML",
    "dependent_computation.ML",
    "odl_module.ML",
    "obelisk_compiler.ML",
    "demo_types.ML",
    "experiments/nat_prover.ML",
    "verified_theorems.ML",
    "mktd2_classification.ML",
    "ordinal_theorems.ML",
    "export_dedukti.ML",
    "peano_inductive_recursion.ML",
    "experiments/unification.ML",
    "experiments/subsumption.ML",
    "experiments/lcf.ML",
    "nbg_compiler.ML",
    "nbg_tactics.ML",
    "nbg_set_algebra.ML",
    "nbg_functions.ML",
    "nbg_relational_algebra.ML",
    "nbg_function_spaces.ML",
    "nbg_power_theorems.ML",
    "nbg_quotients.ML",
    "nbg_orders.ML",
    "nbg_regularity.ML",
    "nbg_choice_theorems.ML",
    "nbg_limitation_of_size.ML",
    "nbg_ordinal_properties.ML",
    "nbg_ordinals.ML",
    "nbg_quat_stage3.ML",
    "nbg_quat_ext.ML",
    "nbg_surface_compiler.ML",
    "nbg_dedukti_exporter.ML",
    "nbg_kernel_bridge.ML"
  ]
  val total = List.length modules
  fun load [] _ = ()
    | load (name :: rest) index =
        (print ("[" ^ Int.toString index ^ "/" ^ Int.toString total ^ "] Loading " ^ name ^ "...\n");
         PolyML.use name;
         load rest (index + 1))
in
  val _ = load modules 1
  val _ = print "[SUCCESS] All listed Obelisk ML modules loaded successfully.\n"
end;
