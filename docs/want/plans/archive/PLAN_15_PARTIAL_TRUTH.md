# Plan 15: the consistency selector by partial truth definitions

Item 3 of issue #39: Section 3 of S. Artemov, arXiv:2403.12272, read on 2026-12-30.

State, 2026-12-31: both stages are built. Stage A: `program/mktds/mktds_partial_truth.ML` and `mktds_contentual_proofs.ML` with the files that their notes name. Stage B, by a shorter way than the one below: `program/mktds/mktds_uniform_selector.ML`, notes in
`mktds_invariant_statements.ML.dev.md`. The selector that was
there before: `docs/explain/SELECTOR_PROOFS.md`.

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

1. Done. The value of a term as a formula of PA: a finite computation, and not a system of rules like the 50 of the proof predicate. Reasons:
   `program/mktds/mktds_partial_truth.ML.dev.md`.
2. Done. Tr_0 for equations by these values; Tr_(n+1) by the cases equation, implication and "for all". The level is the depth of the formula, not its place in the classes Σ_n: then
   no normal form is needed. Tr_n has the parameters y as an assignment, as in the paper. The first version of this plan put numerals into φ instead; the assignment needs no
   theorem about substitutions.
3. Done for sentences: PA proves Tr_n(φ) ⟷ φ for each sentence φ of level n (`truth_definition_is_correct`), and ¬Tr_n(⊥) (`falsity_is_never_true`). For formulas with free
   variables it holds in each complete extension at each assignment (`truth_is_defined`). Step 4 needs no more, because E is a sentence.
4. Done for each proof of a sentence, without the conjunction E (reason: the notes named above): `mktds_contentual_proofs.ML`. Not done: this selector as a function, and that it is
   primitive recursive. What was planned: the level of a proof, the conjunction E, and the selector as a function on proofs that are trees. The proof of `least_consistency_proof_is_unique` is not used.

## Stage B: the verification in PA

The construction of stage A as functions of numbers in PA, and in PA the proof that they give proofs. Tr_n is then needed for a variable n, so it has to be described by one more
system of rules, and step 3 has to be repeated inside PA by induction on the code of φ. This is the largest part: about the size of all `mktds_extension_*.ML` files together
(7000 lines with the files of the judgements), or more. An estimate, not a measurement.
