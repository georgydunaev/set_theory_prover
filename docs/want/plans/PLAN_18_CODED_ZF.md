# Plan 18: ZF as a coded theory, and its own consistency scheme

The ZF part of item 6 of issue #39: S. Artemov, arXiv:2403.12272, Section 4.1, says that ZF proves its own consistency scheme as PA does. For PA and PA with one more axiom
this is done (`program/mktds/mktds_added_axiom.ML.dev.md`). Written on 2026-12-30; nothing is built.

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

1. The deduction theorem for PA with a class z of axioms.
2. The general theorem, the first half of Section 4.1: if PA recognises the conjunctions of members of z (it proves for each number that it is one, or that it is none, and proves
   that it does so), then PA with z proves its own consistency scheme. "Recognises" is a hypothesis here, as `isProofFormula` was one at first.
3. The theory `set_theory`.
4. The hypothesis of step 2 for it. It needs about 30 more rules, for the kinds of judgement "a is an axiom for sets" and "k is a conjunction of axioms for sets", in
   `mktds_judgements.ML` and `mktds_judgement_rules.ML`. The files after them go through the list of rules, so they should follow without a change; this is the first thing to try.
   The cost: a check of nearly all MKTDS libraries takes 7 minutes with 50 rules, and would take longer with 80.
