(* program/mktds/mktds_truth_recursion_laws.ML: the programs that the steps of the recursion along a formula are made of. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_truth_recursion.ML.dev.md. *)
use "mktds/mktds_truth_recursion_steps_statements.ML";
use "mktds/mktds_truth_recursion_parts.ML";
use "mktds/mktds_truth_recursion_parts_codes.ML";
use "mktds/mktds_truth_recursion_tables.ML";
structure MKTDSTruthLaws =
struct
  local
    structure RS = MKTDSTruthRecursionStatements
    structure ST = MKTDSTruthStepStatements
    val assume = MKTDSPedestal.assume
  in
    val value_of_variable = assume RS.value_of_variable
    val value_of_zero = assume RS.value_of_zero
    val value_of_next = assume RS.value_of_next
    val value_of_sum = assume ST.value_of_sum
    val value_of_product = assume ST.value_of_product
    val decision_of_equation = assume ST.decision_of_equation
    val decision_of_falsity = assume RS.decision_of_falsity
    val decision_of_implication = assume ST.decision_of_implication
    val decision_of_bounded_all = assume ST.decision_of_bounded_all
    val table_without_quantifier = assume RS.table_without_quantifier
    val table_of_some = assume RS.table_of_some
    val table_of_all = assume RS.table_of_all
  end
end;
