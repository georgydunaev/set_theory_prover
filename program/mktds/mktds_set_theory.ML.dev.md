# program/mktds/mktds_set_theory.ML, mktds_added_axioms.ML, mktds_set_provability.ML

ZF as a coded theory that proves its own consistency scheme: the ZF part of item 6 of issue #39. Plan, with the choice between ways to code ZF: `docs/want/plans/PLAN_18_CODED_ZF.md`.

## The theory

- `set_theory` is Peano arithmetic, PA, with the class `set_axioms`. The new signs are ∈ and a quantifier ∀ˢ for sets; the quantifier of PA is for numbers, and a free variable of a
  theorem stands for a number. The numbers are a set, 0 is ∅ and S(x) is x ∪ {x}.
- `[WHY]` So this is not ZF itself, but ZF with names for the numbers and for +, ·, S and 0, an extension by definitions. That it proves nothing new about sets is not proved here.
- `set_axioms` holds for all sets as values of its free variables and is closed under both quantifiers. `[WHY]` The class is needed besides PA: from an axiom of PA with the free
  variable z, "for all sets z" does not follow. `guarded_instances` has the reason.
- `[WHY]` The axioms that are no schemes are one sentence, `set_axiom`: one rule instead of eight. Pairs, unions, powers and collection are stated with "contains", and separation gives
  the exact sets.
- The formula c in a separation or collection axiom can speak of numbers too, and can have the set z free.

## Proofs

- `deduction_theorem` (`mktds_added_axioms.ML`): c is provable from a theory d and a class z of axioms exactly if d proves k ⟶ c for a conjunction k of members of z. `[WHY]` No list of
  axioms: `conjunctions(z)` is closed under one operation for two members, so no order and no length has to be spoken of.
- `isSetProof(w, c)`: w is a pair (u, k), where k is such a conjunction and u a proof of k ⟶ c in PA. It is one more kind of judgement (`mktds_judgements.ML`), with 20 more rules for it,
  for the axioms and for the conjunctions. Everything that is proved for all rules, such as `true_is_proved`, so holds for these proofs, without a change in the files between.
