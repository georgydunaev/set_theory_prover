# program/mktds/mktds_set_theory.ML, mktds_added_axioms.ML, mktds_extension_derivations.ML, mktds_extension_set_proofs.ML, mktds_set_provability.ML, mktds_set_consistency.ML

ZF as a coded theory that proves its own consistency scheme: the ZF part of item 6 of issue #39. Plan, with the choice between ways to code ZF: `docs/want/plans/archive/PLAN_18_CODED_ZF.md`.

## The theory

- `set_theory` is Peano arithmetic, PA, with the class `set_axioms`. The new signs are ∈ and a quantifier ∀ˢ for sets; the quantifier of PA is for numbers, and a free variable of a
  theorem stands for a number. The numbers are a set, 0 is ∅ and S(x) is x ∪ {x}.
- `[WHY]` So this is not ZF itself, but ZF with names for the numbers and for +, ·, S and 0, an extension by definitions. That it proves nothing new about sets is not proved here.
- `set_axioms` holds for all sets as values of its free variables and is closed under both quantifiers. `[WHY]` The class is needed besides PA: from an axiom of PA with the free
  variable z, "for all sets z" does not follow. `guarded_instances` has the reason.
- `[WHY]` The axioms that are no schemes are one sentence, `set_axiom`: one rule instead of eight. Pairs, unions, powers and collection are stated with "contains", and separation gives
  the exact sets.
- `coded_set_axioms` are the members of `set_axioms` that are trees; the comment at its definition says why.
- The formula c in a separation or collection axiom can speak of numbers too, and can have the set z free.

## Proofs

- `deduction_theorem` (`mktds_added_axioms.ML`): c is provable from a theory d and a class z of axioms exactly if d proves k ⟶ c for a conjunction k of members of z. `[WHY]` No list of
  axioms: `conjunctions(z)` is closed under one operation for two members, so no order and no length has to be spoken of.
- `isSetProof(w, c)`: w is a pair (u, k), where k is such a conjunction and u a proof of k ⟶ c in PA. It is one more kind of judgement (`mktds_judgements.ML`), with 20 more rules for it,
  for the axioms and for the conjunctions. Everything that is proved for all rules, such as `true_is_proved`, so holds for these proofs, without a change in the files between.
- `proofs_of_set_theory`: `set_theory` proves c exactly if some w with `isSetProof(w, c)` exists. So the judgement speaks of the right theory.

## The scheme

`set_theory_proves_consistency_scheme`. `code_set_proof_of(r)` is "n_ is a proof of the formula with the number r"; `code_set_provable_at(r)` is "this formula is provable in `set_theory` at
the numeral of n_". The proof is one of PA, found in a complete extension of PA at each point n (`mktds_complete_extensions.ML.dev.md`), and has two cases:

- n is a proof of falsity: then falsity is provable from the axioms, so each formula is, and "n is no proof of falsity" too (`falsity_gives_all`).
- n is none: then PA proves this at the numeral of n (`untrue_is_refuted_at`), and what PA proves is provable from the axioms.

`[WHY]` No use of `consistency_scheme_provable`, the general theorem behind the scheme of PA: it asks for a provability operator, and the two cases need less.
`MKTDSExtensionDerivations` turns a derivation with hypotheses into a theorem about provability in the extension, by combinators; the older files do such steps one by one.

## Not as one formula

`set_theory_does_not_prove_consistency`. `[WHY]` No fixed points and no conditions of Löb for "provable in `set_theory`": a proof in `set_theory` that falsity is not provable there uses one
conjunction k of axioms. PA proves that falsity is provable in `set_theory` if k is refutable in PA (`passes_on`). So the argument is Löb's theorem for `k --> falsity` in PA:
`generated_consistency_unprovable` in `mktds_provability_logic.mktds`, which serves the theories with listed axioms too.
