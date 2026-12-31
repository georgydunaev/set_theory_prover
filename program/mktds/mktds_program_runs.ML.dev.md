# program/mktds/mktds_program_runs.ML, mktds_extension_listed_proofs.ML, mktds_listed_provability.ML, mktds_listed_consistency.ML, mktds_listed_proof_notion.ML, mktds_listed_selector.ML, mktds_theory_listings.ML, mktds_tree_encodings.ML, mktds_tower_program.ML, mktds_set_theory_program.ML

Section 4.1 of S. Artemov, arXiv:2403.12272, for PA with infinitely many axioms: PA with the axioms that a program lists proves its own consistency scheme, and, if it is
consistent, not its consistency as one formula. For PA with one more axiom: `mktds_added_axiom.ML.dev.md`.

## The theories

- `axioms_listed_by(p)` has the results of the program p for all trees, and `theory_listed_by(p)` is PA with these axioms.
- `[WHY]` A program and no formula of PA describes the axioms. A formula would be a hypothesis: PA must prove it for each axiom. A program has runs, and PA can check a run step by step.
- The programs (`mktds_tree_programs.ML`) are the primitive recursive functions on trees. By the usual argument, on paper and not proved here, their classes of results are the recursively
  enumerable classes of trees, besides the empty one. The theory for the empty class is PA.
- An axiom is a tree here, as for `theory_with_axiom`: only trees have numbers. An axiom that is given as a tree has its number in PA.
- `isListingOf(p, d)`: p lists the axioms of d besides those of PA. What is proved for `theory_listed_by(p)` then holds for d (`mktds_theory_listings.ML`). So it holds for the extensions of ZF: below.

## Runs, listings and proofs

- `tree_runs` is a least class: a run w of p for x with the result y holds the runs of the steps that it needs, each with its program, input and result. The table `steps` has one row for
  each step. `runs_compute` and `computations_have_runs`: a run exists exactly if p gives y for x. `[WHY]` Two rows for the leaves ∅ and {∅}, and four for the start of a
  recursion: a rule must show its conclusion as a tree, so "x is a leaf" cannot be a premise.
- `axiom_listings`: a listing v shows how a conjunction k is built from ⊤, axioms that p lists, each with its run, and "a and b". `[WHY]` Conjunctions and no lists: `mktds_set_theory.ML.dev.md`.
- `isListedProof(w, p, c)`: w holds a listing of a conjunction k and a proof of k ⟶ c in PA. `proofs_of_listed_theory` says that this speaks of the right theory.
- These are three more kinds of judgement (`says_run`, `says_listed`, `says_listed_proof`) with 19 rules, so all that is proved for all rules holds for them. The step of a recursion has 11 variables:
  the formulas have 11 places and 11 names for them (`F.places`, `F.more_names`). `[WHY]` The theorems about refuted steps take only the names that their rule needs (`own_parts`), because
  the time for all 11 was four times that for 6.

## The scheme

- `listed_theory_proves_consistency_scheme`: as for `set_theory` (`mktds_set_theory.ML.dev.md`), in two cases. If n is a proof of falsity, each formula is provable. If not, PA proves this at the numeral of n.
- p stands in the formulas by its quotation. `[WHY]` A variable for a closed term, with the equation "it is the quotation of p", keeps the formulas small.
- `listed_theory_does_not_prove_consistency`: a proof uses one conjunction k of axioms; the rest is Löb's theorem for `k --> falsity` in PA (`generated_consistency_unprovable` in `mktds_provability_logic.mktds`).

## The selector

- `listed_selector_is_primitive_recursive` and `listed_selector_gives_least_proofs`: as for PA, by the same functors (`mktds_decision_programs.ML.dev.md`, "Notions of proof").
- The search is for the least w with "w is a proof in `theory_listed_by(p)`". A proof u of c in PA gives such a w with the empty listing of ⊤. A proof w of ⊥, with the listing v of k and
  the proof u of k ⟶ ⊥, gives a proof of each c from the same v.
- `[WHY]` That PA itself, and not only the theory, proves which number is the least proof: the statement is about a judgement that PA decides.

## Codes of trees

- `mktds_tree_encodings.ML`. `[WHY]` A program cannot tell ∅ from {∅}, since both are leaves. In the codes (`isEncodingOf`) the two differ in shape, and `tree_decoder` gives the tree of a code.
- `along_trees` makes a program that goes along a tree, given by its code, from what it does at ∅, at {∅} and at a pair. Its instances: `quotation_program` gives a code of the quotation of the
  tree, `number_program` its number.

## Example 4

- `mktds_tower_program.ML`: some program lists the axioms Con(A(0)), Con(A(1)), ... of the union of `consistency_tower` (`mktds_added_axiom.ML.dev.md`). So the union is a theory of the kind
  above, and it is consistent. Its scheme and the non-provability of its consistency follow without hypotheses.
- `[WHY]` The formula A(n + 1) holds a quotation of A(n), and the quotations of ∅ and {∅} differ. So the program works on codes of trees.
- `[WHY]` `union_has_listing` says that a program exists and does not name it: the codes of the large closed parts of the formulas are only known to exist (`trees_have_codes`), and writing them
  down would give a term of the size of the proof predicate of PA.
- The program is given x and counts the steps to the right in the tree x. So each A(n) is reached, and nothing else.

## ZF and its extensions

- `mktds_set_theory_program.ML`: some program lists the axioms of `set_theory`. It takes each tree e as a code of a tree c and asks PA whether the number of the judgement "c is an axiom for
  sets" is a true number (`numbers_are_decided`). If so, its result is c, else a fixed axiom.
- `[WHY]` It asks PA, and does not test the shape of c: the 89 rules for judgements already say what an axiom is, and PA decides them. That PA answers rightly is `numbers_proved_true_are_true`
  and `numbers_proved_untrue_are_untrue` (`mktds_decision_programs.ML.dev.md`, "True numbers").
- For a program p, one program gives for (u, f) the result of p for u, if f is a leaf, and else that of the program for `set_theory` (`set_theory_extensions_have_listings`).
- For `set_theory` itself the two results are already in `mktds_set_provability.ML` and `mktds_set_consistency.ML`, with its own kind of judgement. With `set_theory_has_listing` the
  selector of its scheme is primitive recursive too: `listed_selector_is_primitive_recursive`.
