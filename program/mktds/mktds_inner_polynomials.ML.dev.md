# program/mktds/mktds_inner_polynomials.ML, mktds_inner_polynomial_laws.ML, mktds_inner_polynomial_sums.ML, mktds_inner_products.ML, mktds_inner_product_selector.ML, mktds_recognised_polynomials.ML

Example 2 of arXiv:2403.12272 inside PA: PA proves for all x and y, if x and y are numbers of polynomials, then for the number u of some polynomial "x · y = u" has a proof in PA.
The programs of `mktds_polynomial_products.ML` treat the same example outside, in MKTDS.

- The variables x and y of PA run over all its numbers. `[WHY]` So the proof is made for the points of an arbitrary complete extension of PA, also for polynomials that no numeral of a natural
  number names, and `proves_from_complete_extensions` gives the theorem of PA.
- "x is the number of a polynomial" is a formula with a finite set as certificate. The set has entries (0, w) for a power w, and (1, (w, s)) for a sum s of terms a · w, a · (w · x), ...
  Each entry comes from others by one of four rules. `[WHY]` One set for both kinds of entries: only one lemma about joined sets is needed. `[WHY]` The entries have no order, so a new entry
  never moves the others.
- `[WHY]` Each rule is written once, as a function of the language, and gives a formula of PA and its meaning in an extension. So they cannot differ.
- `[WHY]` Each rule has its own symbol: one formula with all four would be too long to read.
- `define_predicate`: name(t) is "for all n, if n = t, then ...". `[WHY]` Then the meaning of the formula at any term is an instance of one theorem. With t put into the formula,
  each reading would go through all of it again, and the files took five times as long.
- A coefficient is a numeral, by the formula for "a is the numeral of m" that the file on numerals has.
- `[WHY]` No Horner forms here. The products are made directly: a sum for the power w times x is a sum for w · x, and two sums for the same w are added from the highest coefficient down.
  Each step is a law of PA, put in by `law`, and the induction is over the way in which a sum was made.
- `[WHY]` u_ and vp are bound names in places where the usual names would be captured: v0 is bound in the formula for "PA proves", and vw in the formulas of the evaluation.
- The selector is a formula, `code_selects_product(x, y, n)`: n is the least pair of the number u of a polynomial and a proof of x · y = u. PA proves that exactly one such n exists.
  `[WHY]` A term s(x, y) as in the article needs a language with symbols for primitive recursive functions. PA has only 0, successor, + and ·, so there a selector is a formula.
- `recognised_terms_are_polynomials`: a term is a polynomial exactly if PA proves the formula for its number. `[WHY]` The product is only worth something if the formula says the right thing.
  It is a theorem about terms. For a number that is not the number of a term nothing is claimed.

Not done: a proof in PA that the primitive recursive selector of `mktds_polynomial_products.ML` is right. The least pair is another selector, so the two may give different proofs.
