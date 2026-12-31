# program/mktds/mktds_invariant_*.ML, mktds_letter_*.ML, mktds_inner_*.ML, mktds_uniform_*.ML

Section 3 of Artemov's article inside PA, by one invariant for each number. Words (point, reading, atom, numeral): `mktds_complete_extensions.ML.dev.md`;
the truth formulas: `mktds_partial_truth.ML.dev.md`.

- `[WHY]` The level of the truth formula Tₙ is a number and not a depth: "Tₙ meets Tarski's conditions for each formula with a number at most n". Each
  formula in a proof x has a smaller number than x, so Tₓ serves for all of x. No theorem about depths inside PA is needed, and x need not be a proof.
- `[WHY]` The statements speak of a formula t that may be any formula. PA proves them once, for the *letter*, a sign that no axiom mentions. The axiom
  schemes of PA as coded admit it, since they range over all codes. A formula put for the letter in this one proof gives the proof for each Tₙ.
- `[WHY]` `code_wrapped(p, t)` is what is put for the letter: it says the same as t, and its only free variable is n_, visibly. So a term is put for n_
  without going into t.
- `[WHY]` The name p must not occur in the proof into which the formula is put, but it occurs in the statement of the next step. So two names take turns.

The result: `uniform_selector_exists` (`mktds_uniform_selector.ML`). In h (a complete extension of PA) the way is: `mktds_invariant_*` PA proves the four statements for the letter;
`mktds_letter_*` a formula is put for the letter in these proofs; `mktds_inner_run*`, `mktds_inner_programs.ML`, `mktds_inner_recursion.ML` programs in h; `mktds_uniform_*` the recursion.
`mktds_inner_examples.ML` and `mktds_inner_schemes.ML`: Example 3 and Proposition 2(i) of the paper in PA.

## The invariant (mktds_invariant_*.ML)

- `[WHY]` Junk is allowed: in h the axioms K, S and double negation, and substitutions, may have parts that are no formulas. A shape that is no formula is not true by t, so
  `truth_agrees` (absent variables) and `substitution_is_true` go by the shape and not by "x is a formula".
- `[WHY]` `mktds_invariant_values.ML` beside the theorems for terms: an axiom may hold an equation of numbers that are no terms, as S of a variable whose name is no name. Such a number can
  have a value too. So the induction is on the number.
- `[WHY]` `code_value_at`: `code_evaluates` takes the assignment from the variable t_, but the inductions speak of two assignments.
- `[WHY]` `invariant_starts` needs no fact about the number 0: `truth_from` asks only about smaller numbers, and there are none.
- `[WHY]` The letter is uniform (`isUniformIn`) without the axioms of replacement: in h its value is the code of the sign applied to the point, for each assignment.
- `[WHY]` The hypothesis of `truth_agrees` is "e and f give the same everywhere, or y is absent": under a quantifier that binds y itself, y may occur, but both updates give it the same value.

## The letter (mktds_letter_*.ML)

- `[WHY]` A template is a term of PA with the variable n_. So "formula ↦ proof" is built from pairs and constants, and a program follows it.
- `[WHY]` The image of a code is defined for all sets by recursion. So no lemma asks first whether something is a formula.
- `[WHY]` The wrapper name is the first name of the pair s. The pair (q, q) leaves names alone, (p, q) swaps them: one theorem serves both turns of the names.
- `[WHY]` "q does not occur in the proof" is said as `isBelow(u, q)`: one parameter is above all four proofs, and each part of a tree is below it.
- `[WHY]` `first_name` is q_: v4 and v5 are bound in `truth_from`, so another name can not be put for them.
- `[WHY]` One lemma for each symbol (`image_lemma`, `own_lemma`, `absence_lemma`): opened formulas name their parts more than once and grow without bound.
- `[WHY]` `isInnerLetterFormula` speaks of all points and `isLetterFormula` of the trees of MKTDS only. The induction in h needs the first one.

## Programs in h (mktds_inner_*.ML)

- `[WHY]` Uniqueness of results is an induction on the first run and an inversion of the second. Totality of recursion is an induction along "t is a tree", with the programs bound in the formula.
- `[WHY]` The recursion along a numeral uses this totality: the results at the tags and signs in the tree of a numeral need no care.
- `[WHY]` Each symbol has a program of its own (`inner_program_of_f`), so `truth_from` is opened once. A closed constant is shown to be a tree as a code (`plain_tree`): opening it down
  to its names takes minutes.
- `[WHY]` In Proposition 2(i) "exactly one y" is stated, since s is described by a formula. In Example 3 s(x) is a term. a at the numeral q is "for all n_, if n_ = q, a", as in
  `open_provability`: no substitution is calculated.
- `[WHY]` Example 3 has the premise "x is the number of a tree": without it the statement is false (`double_negation_selected_only_for_trees`).

## The selector (mktds_uniform_*.ML)

- The state for a numeral q is (X, C): C proves "code_wrapped(p, X) meets the conditions up to q". A step makes two formulas, with the two names in turn.
- `[WHY]` `code_good_state` says `isGoodStateIn` as a formula of PA, because an induction in h needs a formula.
- `[WHY]` The correctness of s for the numerals of MKTDS goes through h: `true_proofs_are_proofs`, since PA refutes "y is a proof of a" if it is false, and PA is consistent.

## Traps

- `at_points` keeps one theorem for each statement and does not look at its hypotheses. For a theorem with local hypotheses use `allInE`. The sign is "side condition: a twice".
- `code_functional`, `code_agree_outside`, `code_same_assignment` bind v4, u_ and v3; `code_value_at` binds t_, a_, b_, c_; `code_program_gives` binds the last of `F.more_names`; `code_total` v9 and v10.
- `assignments_have_updates` binds f', and `MKTDSExtensionTermValues.by_value` needs the name e for the assignment.
