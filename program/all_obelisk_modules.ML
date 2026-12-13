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
    "mktd3/dependent_syntax.ML",
    "odl/dependent_lexer.ML",
    "odl/dependent_parser.ML",
    "mktd3/dependent_eval.ML",
    "mktd3/dependent_typechecker.ML",
    "odl/dependent_computation.ML",
    "odl/odl_module.ML",
    "odl/obelisk_compiler.ML",
    "compiler/compiler_ir.ML",
    "compiler/compiler_erasure.ML",
    "compiler/compiler_lifting.ML",
    "compiler/compiler_printer.ML",
    "compiler/compiler_driver.ML",
    "mktd3/demo_types.ML",
    "experiments/nat_prover.ML",
    "mktd3/verified_theorems.ML",
    "mktd3/mktd2_classification.ML",
    "mktd3/ordinal_theorems.ML",
    "site/export_dedukti.ML",
    "mktd3/peano_inductive_recursion.ML",
    "experiments/unification.ML",
    "experiments/subsumption.ML",
    "experiments/lcf.ML",
    "nbg/nbg_compiler.ML",
    "nbg/nbg_tactics.ML",
    "nbg/nbg_set_algebra.ML",
    "nbg/nbg_functions.ML",
    "nbg/nbg_relational_algebra.ML",
    "nbg/nbg_function_spaces.ML",
    "nbg/nbg_power_theorems.ML",
    "nbg/nbg_quotients.ML",
    "nbg/nbg_orders.ML",
    "nbg/nbg_regularity.ML",
    "nbg/nbg_choice_theorems.ML",
    "nbg/nbg_limitation_of_size.ML",
    "nbg/nbg_ordinal_properties.ML",
    "nbg/nbg_ordinals.ML",
    "nbg/nbg_quat_stage3.ML",
    "nbg/nbg_quat_ext.ML",
    "nbg/nbg_surface_compiler.ML",
    "nbg/nbg_dedukti_exporter.ML",
    "nbg/nbg_kernel_bridge.ML"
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
