# Plan 18: ZF as a coded theory, and its own consistency scheme

The ZF part of item 6 of issue #39: S. Artemov, arXiv:2403.12272, Section 4.1, says that ZF proves its own consistency scheme as PA does. For PA and PA with one more axiom
this is done (`program/mktds/mktds_added_axiom.ML.dev.md`). Written on 2026-12-30. State: `program/mktds/mktds_set_theory.ML.dev.md`.

## What to code

ZF with a second quantifier for numbers, called `set_theory` here:

- The quantifier of PA ranges over the numbers, a new sign ∀ˢ over all sets. The other new sign is ∈, between terms of PA.
- All axioms of PA are axioms, with induction for all formulas, also those that speak of sets. Then the axioms of logic for ∀ˢ, the axioms of ZF, and that the numbers are a set.
- A free variable stands for a number. Under ∀ˢz the variable z can be any set. `[WHY]` So "for all z" of the kind ∀ˢ can not be put before each axiom of PA: (∀y, c) ⟶ c(z) is
  wrong for a set z that is no number. A second class of axioms holds for all sets, with (∃y, y = t) ⟶ (∀y, c) ⟶ c(t) in place of this one, and is closed under both quantifiers.
- `[WHY]` The other axioms of PA can hold for all sets, if S(x) is x ∪ {x}, and + and · are defined on a set that is no number from its last part that is no successor.

`[WHY]` ZF itself has no signs 0, S, + and ·, so "ZF proves its consistency scheme" speaks of a translation of PA into ZF. For the scheme PA would have to prove that the translation of
each theorem of PA is provable in ZF, which repeats most of the `mktds_extension_*.ML` files. Here PA is a part of the theory, and what PA proves about provability is
used as it is. The theory is an extension of ZF by definitions. This is an argument on paper, and no theorem here will say it; the result must be stated with this remark.

`[WHY]` Not ∈ as one more sign of PA with the quantifier that is there, though it would need about half of the new rules. The standard numbers with a relation that satisfies finitely many
sentences of a complete extension of ZF are a model of its finite parts, so that theory has the same theorems about ∈ alone as ZF. But its numbers are all objects, and not the set ω, so its
"consistency" would not be the formula that ZF has for it. Separation and replacement would have to be restricted to formulas without the signs of PA besides, or the theory is inconsistent.

## Provability

The 50 rules of `mktds_judgements.ML` describe the proofs of PA. A second set of rules for the proofs of `set_theory` is not needed: by the deduction theorem c is provable from PA and
a class z of axioms exactly if PA proves k ⟶ c for a conjunction k of members of z. "Conjunction" is a class with one closing rule, so two such k have a common one, and nothing is
said about lists.

## Steps

1. Done: the deduction theorem for a theory with a class z of axioms (`mktds_added_axioms.ML`).
2. Done: the theory `set_theory` (`mktds_set_theory.ML`).
3. Done: 20 more rules in `mktds_judgements.ML`, for the axioms for sets, their conjunctions, and proofs from them. `[WHY]` Not a general theorem for each class z that PA recognises:
   what "recognises" asks for is what the rules give, so only their kinds of judgement could satisfy it.
4. Done (`mktds_set_provability.ML`): `set_theory` proves for each x that "x is no proof of ⊥ from the axioms of `set_theory`" is provable in it.
5. It does not prove its consistency as one formula, if it is consistent. This needs the conditions of Löb for "provable in `set_theory`", and that each theorem which is a tree has a
   proof which is a tree (`mktds_tree_proofs.ML` has this for PA).
