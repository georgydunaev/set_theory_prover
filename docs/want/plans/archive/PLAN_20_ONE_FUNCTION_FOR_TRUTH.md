# Plan 20: one primitive recursive function for the proofs of Proposition 1

The remark after Proposition 1 of S. Artemov, arXiv:2403.12272. State, 1 January 2027: built, `program_for_sigma` and `program_for_pi` in `program/mktds/mktds_truth_program.ML`, 51 files. How it was done: `program/mktds/mktds_truth_program.ML.dev.md`. The text below is the plan as it was written before.

## What is proved and what is missing

`truth_is_correct` (`program/mktds/mktds_sigma_truth_in_arithmetic.ML`): for each n, each Σₙ formula c and each list t of its variables, PA proves "c is true with the values of t ⟷ c". The same for Πₙ.
Missing: one program that computes such a proof from n, c and t.

`[WHY]` The present proof cannot be turned into a program. It shows that the formula holds in every complete extension of PA, and concludes by the completeness theorem that a proof exists. That
gives no proof and no bound for its size. A search for the least proof always ends, but nothing shows that it is primitive recursive.

`[WHY]` The two tools that look close do not give it:

- `mktds_uniform_*.ML` puts a formula for a letter in four fixed proofs. Here no fixed proof is enough: in "c is true ⟷ c" the formula c stands itself, with its free variables, so the
  proof grows with c, one step for each symbol of c.
- `program_of_term` and `programs_are_total_in_arithmetic` show that PA knows a program that we have. They do not make one.

## The statement

Some program p gives, for each n, each code x of a Σₙ formula c and each code y of a list t that covers c, on the input made of n, x and y, a tree that is a proof in PA of
"c is true with the values of t ⟷ c"; and one more program does it for Πₙ. n is a member of ω and is given by a tree that a program can count along.
`[WHY]` The input has codes (`isEncodingOf`) and not the trees themselves: a program cannot tell ∅ from {∅}, so it cannot read the names of variables in c.

## The way

For a new name e, which is in no formula c, let H(t) be "for each name y of t, the list e gives y the value of the variable y". The recursion makes a proof of
S(c): H(t) ⟶ (c is true at e ⟷ c), and in the end the term for t is put for e.

1. **Fixed theorems of PA**, by the completeness theorem: how the formula `code_true_after` treats each symbol, for all numbers of formulas, lists and moves. The conditions for points are in
   `mktds_evaluation_conditions.ML`; each has to become a sentence of PA. A fixed theorem has a fixed proof, and `theorems_have_provers` gives its program.
2. **Laws with formulas a, b as inputs**, each with a program for its proof: equivalent parts under ⟶, ∀ and ∃, putting a term into such a formula, and the use of H(t). The
   contexts of `mktds_proof_contexts.ML` give modus ponens, the axioms and assumptions.
3. **Programs on codes**: which symbol a formula begins with, also for ∃ and the bounded ∀, which are made of other symbols; whether two names are equal; and proofs in PA that quotations of different names
   are different. Beginnings: `mktds_tree_encodings.ML`, `mktds_comparison_programs.ML`.
4. **The prefix**, by recursion on n: if the formulas after the quantifiers are equivalent, so are the formulas with them. With step 1 this gives how `sigma_truth(n)` treats a quantifier, and that it
   agrees with `pi_truth(n − 1)` on formulas that do not begin with ∃.
5. **The recursion on c**: terms, bounded formulas, blocks of quantifiers. t becomes longer under a quantifier, and may already have the name that is bound. So the recursion has to
   prove S(c) for a t that is an input too.
6. **The end**: PA proves H(t) for the term of the list t, by recursion on t; then the function, its correctness, and the row in `docs/explain/SELECTOR_PROOFS.md`, section 4.

## Size

An estimate, not a measurement: 3000 to 5000 lines in 15 to 25 files. The nearest thing done, stage B of [plan 15](PLAN_15_PARTIAL_TRUTH.md) (`mktds_invariant_*`, `mktds_letter_*`,
`mktds_inner_*`, `mktds_uniform_*`, #682), has 27 files with 5244 lines. Steps 1, 2 and 3 do not depend on each other; 4 needs 1 and 2, 5 needs all four. The risk is in steps 2 and 5: variables of c that are bound twice.

What it would add: the remark of the paper itself. No other theorem of `docs/explain/SELECTOR_PROOFS.md` uses it.
