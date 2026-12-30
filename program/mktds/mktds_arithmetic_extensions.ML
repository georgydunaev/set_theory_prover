(* program/mktds/mktds_arithmetic_extensions.ML: PA with one more axiom proves its own consistency scheme, but not its consistency formula.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_added_axiom.ML.dev.md. *)
use "mktds/mktds_operator_with_axiom.ML";
use "mktds/mktds_consistency_selector.ML";
structure MKTDSArithmeticExtensions =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSSelectorProofs MKTDSAddedAxiom
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure OP = MKTDSOpenProvability
    structure OW = MKTDSOperatorWithAxiom
    structure PC = MKTDSProvabilityConditions
    structure S = MKTDSConsistencySelector
    val pa = A.pa
    val plain_tree = MKTDSExtensionReflection.plain_tree
    val theory_with_axiom_is_theory = allIs [d, a] (impI (theory vd) still_a_theory)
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
        val th = impEs (at_with [] [OP.operator, pa] OW.own_consistency_scheme) [A.arithmetic_is_theory, OP.open_provability_is_operator]
      in allInI a M.trees (impEs (at_with [A.member_set ha, A.member_set pe] [va, proof_of_falsity] th) [proofs, others]) end
    (* [WHY] arithmetic_provability here, since only this operator is known to have fixed points *)
    val closed_operator = operator_with PC.operator
    val sa = assume (set va)
    val given_ = [A.arithmetic_is_theory, PC.provability_is_operator]
    val extension_is_operator = allSetI a (at_with [sa] [va] (impEs (at_with [] [PC.operator, pa] OW.operator_with_axiom) given_))
    val extension_has_fixed_points = allSetI a (at_with [sa] [va] (impEs (at_with [] [PC.operator, pa] OW.fixed_points_with_axiom) (given_ @ [PC.operator_has_fixed_points])))
    val extension_does_not_prove_consistency =    (* sets a. if PA with a is consistent, it does not prove: falsity is not provable from a *)
      let
        val h = assume (consistent extension)
        val facts = [impE (at_with [] [pa, va] theory_with_axiom_is_theory) A.arithmetic_is_theory, allSetE extension_is_operator sa, allSetE extension_has_fixed_points sa, h]
      in allSetI a (impI (concl h) (impEs (at_with [] [closed_operator, extension] consistency_unprovable) facts)) end
  end
end;
