(**
  Master loader for the selected Obelisk ML modules below.
  Run from program/. Successful loading checks compilation and any checks
  executed by these modules; it is not a proof of pedestal soundness.
**)

local
  (* [WHY] Derive progress counts from the actual load list so they cannot
     drift when a module is added or removed. Preserve dependency order. *)
  val modules = [
    "shared/libs/unicodedefs.ML",
    "shared/libs/system_names.ML",
    "mktd3/pedestal/dependent_syntax.ML",
    "mktd3/odl/dependent_lexer.ML",
    "mktd3/odl/dependent_parser.ML",
    "mktd3/pedestal/dependent_substitution.ML",
    "mktd3/pedestal/dependent_reduction.ML",
    "mktd3/pedestal/dependent_definitions.ML",
    "mktd3/pedestal/dependent_eval.ML",
    "mktd3/pedestal/dependent_typechecker.ML",
    "mktd3/odl/dependent_computation.ML",
    "mktd3/odl/odl_module.ML",
    "mktd3/odl/obelisk_compiler.ML",
    "mktd3/compiler/compiler_ir.ML",
    "mktd3/compiler/compiler_erasure.ML",
    "mktd3/compiler/compiler_lifting.ML",
    "mktd3/compiler/compiler_printer.ML",
    "mktd3/compiler/compiler_driver.ML",
    "mktd3/library/demo_types.ML",
    "experiments/nat_prover.ML",
    "mktd3/library/verified_theorems.ML",
    "mktd2/mktd2_classification.ML",
    "mktd3/library/peano_inductive_recursion.ML",
    "experiments/unification.ML",
    "experiments/subsumption.ML",
    "experiments/lcf.ML",
    "mktd3/surface/proof_expressions.ML",
    "mktd3/surface/proof_expression_tactics.ML",
    "mktd3/library/nbg_set_algebra.ML",
    "mktd3/library/nbg_functions.ML",
    "mktd3/library/nbg_relational_algebra.ML",
    "mktd3/library/nbg_function_spaces.ML",
    "mktd3/library/nbg_power_theorems.ML",
    "mktd3/library/nbg_quotients.ML",
    "mktd3/library/nbg_orders.ML",
    "mktd3/library/nbg_regularity.ML",
    "mktd3/library/nbg_choice_theorems.ML",
    "mktd3/library/nbg_limitation_of_size.ML",
    "mktd3/library/nbg_ordinal_properties.ML",
    "mktd3/library/nbg_ordinals.ML",
    "mktd3/library/nbg_quat_stage3.ML",
    "mktd3/library/nbg_quat_ext.ML",
    "mktd3/surface/proof_expression_reader.ML",
    "mktd3/surface/proof_expression_to_pedestal.ML"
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
