(* program/mktds/mktds_operator_with_axiom.ML: from a map b that says what d proves, the map that says what d with the axiom a proves: "c is provable
   from a" is "a --> c is provable". Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_added_axiom.ML.dev.md.
   The theorems on it: mktds_provability_with_axiom.mktds. *)
use "mktds/mktds_theory_files.ML";
use "mktds/mktds_added_axiom.ML";
structure MKTDSOperatorWithAxiom =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSSelectorProofs
    val (x', y') = (V "@x", V "@y")
    val pairs = eq (Var y') (box vb (oimp va (Var x')))
  in
    val () = define_term ("provability_with_axiom", ["b", "a"], pairs_with x' y' pairs)
    val value_with_axiom =          (* a provability operator b of d, sets a and c: the map with a takes c to b(a --> c) *)
      let
        val operator' = sy "provability_with_axiom" [vb, va]
        val long = box vb (oimp va vc)
        val sets = [assume (set va), assume (set vc)]
        val th = value_of_pairs (formula_set sets long :: sets) (x', y', pairs) (vc, long) (refl long) (fn _ => fn h => h)
        val th = move (fn w => eq (box w vc) long) (sym (unfold [V "@pair", x', y'] operator')) th
      in allIs [b, d] (impI (sy "isProvabilityOperator" [vb, vd]) (allSetIs [a, c] th)) end
    (* the same as an equation, from |- b is a provability operator of d, |- set a and |- set c *)
    fun value_at h_operator sa sc = case concl h_operator of
        Node (_, _, [b, d]) => allSetE (allSetE (impE (at_with [] [b, d] value_with_axiom) h_operator) sa) sc | _ => raise MKTDS "value_at"
    val () = List.app MKTDSTheoryFiles.give [("value_with_axiom", value_with_axiom), ("deduction_theorem", MKTDSAddedAxiom.deduction_theorem),
      ("theory_with_axiom_is_theory", MKTDSAddedAxiom.theory_with_axiom_is_theory)]
  end
end;
