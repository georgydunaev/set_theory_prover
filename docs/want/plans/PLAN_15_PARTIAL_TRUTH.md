# Plan 15: the consistency selector by partial truth definitions

Item 3 of issue #39: Section 3 of S. Artemov, arXiv:2403.12272, read on 2026-12-30. Nothing of it is built. What is there: `docs/explain/SELECTOR_PROOFS.md`.

## What the paper does

For each n there is a formula Tr_n(x, y) of PA, the truth of formulas of level n; y has the values of the parameters. PA proves Tr_n(φ, y) ⟷ φ(y) for each φ of level n, and
¬Tr_n(⊥). From a proof D in PA the selector makes this proof in PA:

1. let E be the conjunction of the universal closures of the formulas in D, and n its level;
2. PA proves E ⟷ Tr_n(E), and PA proves E, so PA proves Tr_n(E);
3. PA proves ¬Tr_n(⊥), so ⊥ is not in D.

The construction is primitive recursive, and PA verifies it: PA ⊢ ∀x [s(x) is a proof of "x is no proof of ⊥"].

## What it adds here

The displayed statement has a proof here already, with another selector: `consistency_selector_is_total` says it in PA for the least proof, and
`selector_is_primitive_recursive` says that this function is primitive recursive. So no new theorem about consistency comes from this plan. New are the method, which the paper calls
contentual, the formulas Tr_n, and their Tarski conditions in PA (Proposition 1 of the paper). The last step adds nothing in a formal sense: "x is a proof of ⊥" is decided by PA for each
numeral x, with or without Tr_n. That PA proves the consistency of each of its finite parts (reflexivity) does not follow from this plan: a proof in a finite part can
have formulas of each level, so this needs cut elimination in PA besides.

## Stage A: the proof itself, verified in MKTDS

1. The value of a closed term as a formula of PA. `[WHY]` "PA proves s = t" can not replace it: that a provable equation is true is not provable in PA. It needs a new kind of
   judgement "the term s has the value k", with its rules, so either a second system of rules beside `mktds_judgements.ML`, or new rules in it. A second one is better: the first
   is also the proof predicate.
   The value is the code of a numeral, so that rules on trees can say it: S, sum and product of numerals have two rules each.
2. Tr_0 for equations by these values; Tr_(n+1) by the cases ⊥, implication and "for all", with the formula for substitution that the 50 rules give. The level is
   the depth of the formula, not its place in the classes Σ_n: then no normal form is needed, and a numeral put for a variable keeps the level. So Tr_n needs no y: the
   parameters are put into φ as numerals. Tr_n is defined by recursion on n in MKTDS, as `mktds_iterated_consistency.ML` does it for other formulas.
3. PA proves Tr_n("φ with the numerals of x put in") ⟷ φ(x) for each φ of level n: induction on φ in MKTDS, each step inside a complete extension of PA
   (`mktds_complete_extensions.ML.dev.md`). The numbers x of such an extension need not be standard, so the induction is about φ with a finite list of such numbers.
4. The level of a proof, the conjunction E, and the selector as a function on proofs that are trees. The proof of `least_consistency_proof_is_unique` is not used.

## Stage B: the verification in PA

The construction of stage A as functions of numbers in PA, and in PA the proof that they give proofs. Tr_n is then needed for a variable n, so it has to be described by one more
system of rules, and step 3 has to be repeated inside PA by induction on the code of φ. This is the largest part: about the size of all `mktds_extension_*.ML` files together
(7000 lines with the files of the judgements), or more. An estimate, not a measurement.
