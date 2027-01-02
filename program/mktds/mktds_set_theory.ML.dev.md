# program/mktds/mktds_set_theory.ML, mktds_added_axioms.ML, mktds_extension_derivations.ML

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

## Proofs, the scheme, and consistency as one formula

- `deduction_theorem` (`mktds_added_axioms.ML`): c is provable from a theory d and a class z of axioms exactly if d proves k ⟶ c for a conjunction k of members of z. `[WHY]` No list of
  axioms: `conjunctions(z)` is closed under one operation for two members, so no order and no length has to be spoken of.
- 16 rules for judgements (`mktds_judgements.ML`) say what an axiom for sets is. So a program lists the axioms of `set_theory` by asking PA: `mktds_program_runs.ML.dev.md`, "ZF and its extensions".
- `set_theory_proves_consistency_scheme` and `set_theory_does_not_prove_consistency` are the two general theorems for every theory whose axioms a program lists, at `set_theory`
  (`mktds_theory_listings.ML`). `[WHY]` Until 2027-01-02 both had proofs of their own, with a second kind of judgement for proofs in ZF and a second formula "provable in `set_theory`": step
  for step the same argument as for listed axioms.
- `MKTDSExtensionDerivations` turns a derivation with hypotheses into a theorem about provability in a complete extension, by combinators; the older files do such steps one by one.
