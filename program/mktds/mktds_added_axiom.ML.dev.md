# program/mktds/mktds_added_axiom.ML, mktds_operator_with_axiom.ML, mktds_arithmetic_extensions.ML, mktds_proof_number_pairs.ML, mktds_true_provability.ML, mktds_iterated_consistency.ML, mktds_consistency_tower.ML

Extensions of a coded theory by axioms, and their own consistency. What the theorems say about the paper: `docs/explain/SELECTOR_PROOFS.md`.

## One more axiom

- `[WHY]` A proof from d with the axiom a is treated as a proof of a ⟶ c in d (`deduction_theorem`). So "c is provable from a" is the formula "a ⟶ c is provable", and no
  second proof predicate is needed: the 50 rules of the one for PA describe only the axioms of PA. It is a choice of the formula for "provable in PA + a"; the two
  formulas are equivalent, but PA is not asked to prove that here.
- An operator with this change is again a provability operator, with fixed points if the first has them. So every theorem of `mktds_selector_proofs.ML` with these hypotheses holds
  for the extension too.
- `[WHY]` `extension_does_not_prove_consistency` is about `arithmetic_provability`, and `consistency_scheme_of_extension` about `open_provability`: only the first is known to
  have fixed points, and only the second keeps the free variable n.
- `[WHY]` The scheme is proved for a that is a tree, since only trees have numbers. a may have free variables.

## True provability

- `true_provability_is_proved` is what the consistency of the tower needs: from "PA proves that falsity is provable from A(n)" the consistency of PA alone gives nothing.
- In the standard model the proof predicate speaks of all numbers, and `proof_predicate_of_arithmetic` only of those of trees. `MKTDSProofNumberPairs` is a second instance of
  `MKTDSJudgementPredicate`, for the number of any pair of numerals. `[WHY]` A number that is no such pair is not needed: the formula for "provable" asks for a pair.

## The tower

- `[WHY]` One formula A(n) for all axioms up to n: then a proof from the theory n is a proof of A(n) ⟶ c in PA, for each n in the same way. The axiom that the theory n + 1 adds
  is "PA with the axiom A(n) is consistent".
- A(n) is defined by `MKTDSIteration.iterate` (`mktds_iteration.ML`), which also serves the truth definitions (`mktds_partial_truth.ML.dev.md`). It uses the recursion that
  `mktds_arithmetic_model.ML` has for + and ·. The second argument there is not used, and is 0.
- `[WHY]` The class `consistency_axioms` is a function on ω, as `extension_tower` wants it.

## Traps

- The names in the definition of `theory_with_axiom` catch free variables: theorems about it are proved for a variable d first.
- A theorem about "for all y" in the standard model has the bound name n for the number. `impE` wants the same name.
