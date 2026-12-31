# program/mktds/mktds_chain_recursion.ML, mktds_polynomials.ML, mktds_horner_programs.ML, mktds_horner_sums.ML, mktds_polynomial_forms.ML, mktds_polynomial_products.ML

Example 2 of arXiv:2403.12272: the product of two polynomials is a polynomial, by a selector proof.

- A polynomial is a term as in the footnote of the article: sums are made from the left, x² is x · x, x³ is (x · x) · x, and each power up to the highest has a coefficient, which may be 0.
  A numeral alone is a polynomial. `[WHY]` The highest coefficient may be 0 too: the article does not forbid it, and the product needs no case for it.
- The way: f and g are brought to their Horner forms, these are multiplied, and the result is brought back. Each step gives a proof in PA that the value is the same.
  `[WHY]` A Horner form has one coefficient at each step of a recursion. In the form of the article the power of a coefficient depends on its place.
- `[WHY]` One theorem says that p and s exist, and does not name them: a named program would show its whole text, thousands of symbols, wherever it is used. `product_and_proof` gives one
  program for both, and p and s are its two parts.
- `[WHY]` A recursion takes one argument apart and keeps the other. So the sum of s and t keeps a table with the sums of s and all inner parts of t. A program that takes both apart at once
  would need another form of recursion.
- `[WHY]` `operand_flag`: a program on trees must find out if a term is a numeral or a sum. It looks at one place of the code only.
- `[WHY]` The name of x is none of the names that the laws of PA bind in these files, so each term can be put into a law.
- `[WHY]` The bound names of `product_equations` are f and g, also in the proof of `equation_value`: the pedestal compares formulas with their names.
- That p(f, g) is *the* product needs no other theorem: PA proves f · g = p(f, g), and p(f, g) is one of the polynomials.

Not done: the verification inside PA, ∀x, y [s(x, y) : Product(x, y)]. The selector is verified in MKTDS. Missing for PA are
(1) formulas of PA for "x is the number of a polynomial" and for the product, for example by new rules of `mktds_judgements.ML`;
(2) the proofs of these files once more for the points of a complete extension, also for polynomials that no numeral names: sums, multiples and products of Horner forms by induction inside the
extension, with `detachment` and `instance` as steps of proofs and `mktds_extension_numeral_sums.ML` for the coefficients.
Then the least proof, as in `mktds_consistency_selector.ML`, would be the selector as a formula of PA.
