# program/mktds/mktds_invariant_statements.ML and the files that use it

Section 3 of Artemov's article inside PA, by one invariant for each number. Words (point, reading, atom, numeral): `mktds_complete_extensions.ML.dev.md`;
the truth formulas: `mktds_partial_truth.ML.dev.md`.

- `[WHY]` The level of the truth formula Tₙ is a number and not a depth: "Tₙ meets Tarski's conditions for each formula with a number at most n". Each
  formula in a proof x has a smaller number than x, so Tₓ serves for all of x. No theorem about depths inside PA is needed, and x need not be a proof.
- `[WHY]` The statements speak of a formula t that may be any formula. PA proves them once, for the *letter*, a sign that no axiom mentions. The axiom
  schemes of PA as coded admit it, since they range over all codes. A formula put for the letter in this one proof gives the proof for each Tₙ.
- `[WHY]` `code_wrapped(p, t)` is what is put for the letter: it says the same as t, and its only free variable is n_, visibly. So a term is put for n_
  without going into t.
- `[WHY]` The name p must not occur in the proof into which the formula is put, but it occurs in the statement of the next step. So two names take turns.
