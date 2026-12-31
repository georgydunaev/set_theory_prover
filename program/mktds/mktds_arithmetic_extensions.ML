(* program/mktds/mktds_arithmetic_extensions.ML: PA with one more axiom that is a tree proves its own consistency scheme; if it is consistent,
   it does not prove its consistency formula.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_added_axiom.ML.dev.md. *)
use "mktds/mktds_theory_files.ML";
use "mktds/mktds_provability_logic.mktds";
use "mktds/mktds_provability_with_axiom.mktds";
use "mktds/mktds_operator_with_axiom.ML";
use "mktds/mktds_consistency_selector.ML";
structure MKTDSArithmeticExtensions =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSSelectorProofs MKTDSAddedAxiom
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure OP = MKTDSOpenProvability
    structure PC = MKTDSProvabilityConditions
    structure S = MKTDSConsistencySelector
    val pa = A.pa
    val plain_tree = MKTDSExtensionReflection.plain_tree
  in
    fun operator_with b = sy "provability_with_axiom" [b, va]
    val extension = with_axiom pa va
    val ha = assume (mem va M.trees)
    (* "n_ is a proof of a --> falsity": by the deduction theorem, a proof of falsity from a *)
    val absurd_tree = M.tree [ha] (oimp va code_bot)
    val proof_of_falsity = S.formula_of absurd_tree
    val scheme_formula = value (operator_with OP.operator) (oneg proof_of_falsity)
    val consistency_scheme_of_extension =         (* trees a. PA proves: for each x, "x is no proof of falsity from a" is provable from a *)
      let
        val pe = S.plain_formula absurd_tree
        val te = plain_tree pe
        val tn = plain_tree (MKTDSExtensionTruth.over [pe] (oneg proof_of_falsity))
        val proofs = S.boxed_ absurd_tree (fn w => proves pa (oimp proof_of_falsity w)) (OP.at_quotations (allInE S.proofs_give_provability absurd_tree) [absurd_tree])
        val others = S.boxed_ tn (fn w => proves pa (oimp (oneg proof_of_falsity) w)) (OP.at_quotations (allInE S.other_numbers_are_recognised absurd_tree) [absurd_tree, tn])
        val th = impE (at_with [] [OP.operator, pa] (MKTDSTheoryFiles.theorem "own_consistency_scheme")) (andI2 A.arithmetic_is_theory OP.open_provability_is_operator)
      in allInI a M.trees (impE (at_with [A.member_set ha, A.member_set pe] [va, proof_of_falsity] th) (andI2 proofs others)) end
    (* [WHY] arithmetic_provability here, since only this operator is known to have fixed points *)
    val closed_operator = operator_with PC.operator
    val extension_is_provability = impE (at_with [] [PC.operator, pa] (MKTDSTheoryFiles.theorem "provability_with_axiom_is_provability")) PC.provability_of_arithmetic
    val extension_does_not_prove_consistency =    (* sets a. if PA with a is consistent, it does not prove: falsity is not provable from a *)
      let val h = assume (consistent extension)
      in allSetI a (impI (concl h) (impE (at_with [] [closed_operator, extension] (MKTDSTheoryFiles.theorem "consistency_unprovable")) (andI2 (allSetE extension_is_provability (assume (set va))) h))) end
  end
end;
