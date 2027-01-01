(* program/mktds/mktds_truth_recursion_laws.ML: the programs that the steps of the recursion along a formula are made of, in one place. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_recursion_claim.ML.dev.md. *)
use "mktds/mktds_truth_recursion_parts.ML";
use "mktds/mktds_truth_recursion_parts_codes.ML";
use "mktds/mktds_truth_recursion_steps.ML";
use "mktds/mktds_truth_recursion_steps_bounded.ML";
use "mktds/mktds_truth_recursion_tables_levels.ML";
structure MKTDSTruthLaws =
struct
  local
    structure B = MKTDSTruthStepBounded
    structure S = MKTDSTruthSteps
    structure T = MKTDSLevelTables
  in
    val (value_of_variable, value_of_zero, value_of_next) = (S.value_of_variable, S.value_of_zero, S.value_of_next)
    val (value_of_sum, value_of_product) = (S.value_of_sum, S.value_of_product)
    val (decision_of_equation, decision_of_falsity, decision_of_implication) = (S.decision_of_equation, S.decision_of_falsity, S.decision_of_implication)
    val decision_of_bounded_all = B.decision_of_bounded_all
    val (table_without_quantifier, table_of_some, table_of_all) = (T.table_without_quantifier, T.table_of_some, T.table_of_all)
  end
end;
