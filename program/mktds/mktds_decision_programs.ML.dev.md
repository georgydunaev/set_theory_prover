# program/mktds/mktds_program_steps.ML, mktds_proof_contexts.ML, mktds_*_programs.ML, mktds_truth_sentences.ML, mktds_bounded_quantifiers.ML, mktds_table_*.ML, mktds_truth_tables.ML, mktds_closed_instances.ML, mktds_numeral_sentences.ML, mktds_true_number_formula.ML, mktds_quotation_sizes.ML, mktds_proof_notions.ML, mktds_least_proofs.ML, mktds_least_proof_search.ML, mktds_recursive_selector.ML

The theorem `selector_is_primitive_recursive`: one program gives for each numeral n of PA the least proof of "n is no proof of ⊥". The programs are those of
`mktds_tree_programs.ML`. What was known before: `mktds_complete_extensions.ML.dev.md`, "Formulas with a free variable". The idea:
`docs/explain/SELECTOR_PROOFS.md`, section 7, step 11.

## The way

1. A program decides "t is a proof at n". For this it decides in PA if a number is a true number (`numbers_are_decided`).
2. A program gives a bound below which there is a proof (`bounds`).
3. A program searches below this bound (`search`). That the search ends well needs the consistency of PA, and so do the tables of step 1 (`contradiction` in
   `mktds_truth_programs.ML`).

## Programs that prove

- `[WHY]` The programs calculate proofs in PA, not values. PA decides a formula with bounded quantifiers by a proof or a refutation, and a
  program that gives this proof decides the formula too. So no second definition of truth has to be compared with PA.
- `[WHY]` A program sees only if a tree is a pair or a leaf: it can not tell the leaf ∅ from the leaf {∅}. So an answer is a flag, ∅ for yes and (∅, ∅) for no, with a proof
  (`isChoiceUnder`).
- `[WHY]` No program follows the code of a formula. For a formula that is given, the ML code goes through it and uses for each connective one theorem of the form "if a and b
  are decidable, so is a ∧ b" (`isDecidable`). The formula with all 89 rules, `code_step`, is one such formula (`step_is_decidable`).
- A *context* is a program m that takes (x, c) to the formula "c under the assumptions x". `[WHY]` The step from a formula p(y) to "for all y up to t, p(y)" needs p(k) for
  each numeral k. With "for all y, if y = k, then p(y)" for p(k) no substitution is calculated: y stays, and y = k is an assumption (`context_layer`).
- In a context programs carry out modus ponens and give the axioms. That there is a program for each theorem of PA too is no condition but a theorem, by induction on the
  theorems: `theorems_have_provers`.
- A *setting* is a context m with a class d of inputs x (`isSetting`). Each "is decidable" and "has a value" is said in a setting, and `layer_is_setting` gives the next one.
- An *outcome* is what a program does in one case of a choice (`two_ways`). Outcomes are put together: `answered` gives the proof as the answer, `through` makes another proof
  first (`by_rule`: by a rule), `further` looks at one more choice. `[WHY]` The program must be the same in all cases, so an outcome also has the program for the case that did
  not happen (`other`).
- `run`: what one program does with one input. `exists_program` makes from a run for the input (x1, ..., xn) the theorem that one program does this for all inputs. In a proof by
  cases the program must be the same in each case. `guessed` gives the run of the other case, of which nothing is known.

## The truth of a number

- `[WHY]` The certificates for n of `mktds_true_numbers.ML` are not calculated. A table has the answers for all numbers below n, each with its proof
  (`isTruthTable`). The set in "a rule leads to n from the smaller numbers in the set" is a variable of a sentence of PA, with the assumption that it is correct up to n
  (`mktds_truth_sentences.ML`). That such a set exists is a theorem of PA.
- `[WHY]` The table is made by recursion on numerals. A table has no numbers beside its entries, so the entry for k < n is found by the difference d, with n = k + S(d),
  which the comparison of k and n gives (`mktds_comparison_programs.ML`).
- `[WHY]` `code_step` is never opened. Substitutions and side conditions treat it, and all symbols without a variable of the sentence, as one part
  (`mktds_closed_instances.ML`), and `shared_trees` has the fact that it is a tree. Steps took minutes or did not end without this.

## The search

- `[WHY]` In a sentence such as `proof_is` the numbers n and t are only in equations, "for all v, if v = t, ...". So numerals and other closed terms are put into it without opening
  it.
- `[WHY]` The programs of `mktds_least_proof_search.ML` give numbers and flags, no proofs. That PA proves something about the result is a fact about it (`Proves`), so its proof need not
  be calculated.
- `falsity_gives_proof`: if n is a proof of ⊥, a proof of any a is a term in n, by the axioms ⊥ ⟶ ¬¬a and ¬¬a ⟶ a. If n is none, PA proves so, and the program gets this
  proof as a tree u. `[WHY]` The number of u is not a numeral that a program could make from the leaves of u, since ∅ and {∅} look the same to it. So
  only a bound is calculated along the tree (`sizes`): the number of a pair grows with its parts.
- The function is on numerals of PA, which are trees. `least_proof_selector` is a class of pairs that does not mention a program.

## Notions of proof

The search is the same for PA and for the theories of `mktds_program_runs.ML.dev.md`. `[WHY]` So `MKTDSLeastProofs` (exactly one number is the least proof) and
`MKTDSLeastProofSearch` (a program finds it) are functors, and a second copy of some hundred lines is not needed. The signature `MKTDS_PROOF_NOTION` in
`mktds_proof_notions.ML` says what they use:

- the formula "t is a proof of the formula with the number r", which is a judgement, so the truth programs decide it;
- `from_falsity`: a proof of ⊥ gives a proof of each formula as a term, with a bound for its number;
- `from_arithmetic`: a proof in PA, given as a tree, is a proof in the theory.

The instances: `MKTDSArithmeticProofNotion` (`mktds_recursive_selector.ML`) and `MKTDSListedProofNotion` (`mktds_listed_selector.ML`). The latter has the program p as a
variable: its theorems hold for all p.

## Traps

- The functors open structures that also bind short names such as `r`, `v` or `is_true`. Their own meanings are set again after the `open`.

- The quantifiers of `gives_w` and `exists_program` bind k and w. So the variables for numerals have other names here.
- In `run_for` a symbol gets a program of its own, `program_of_f`, at its first use. These symbols are not shown in the outline (`program/mktds/site/library_rows.ML`).

## True numbers

- `mktds_true_number_formula.ML`: if PA proves "m is a true number" for a numeral m, it is one, and if PA proves the negation, it is none.
- `[WHY]` "n_ is a true number" (`code_truth`) is a formula about some certificate. Its instances are not decided by one bounded search, so `code_number_is_true` says the same with the least
  certificate, and PA decides that at each numeral. The functors for the proof predicate make it (`MKTDSJudgementPredicate`), with the number itself in place of the number of a judgement.
- In a complete extension of PA the second follows from the first (`isSearchedTrueIn`). So a wrong answer of PA would make PA inconsistent.
