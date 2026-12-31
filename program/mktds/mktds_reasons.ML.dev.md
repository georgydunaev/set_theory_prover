# program/mktds/mktds_reasons.ML: the reason `by`

What the word means for an author: `docs/reference/syntaxes/mktds_file_syntax.tex`, section Proofs in blocks. Tests: `tests/test_mktds_theory_files.py` (accepted proofs, and false statements that must be refused).

- Nothing here is trusted: each inference is a call of the pedestal. A mistake can only refuse too much or take too long.
- The method is a tableau. The negation of the goal and the facts are taken apart; a fact that splits the case waits, and one with a single open member goes first. When nothing is left, a fact "for all x, p" is used for the
  terms at which all members of p but one are refuted by the case (then but two, then with new terms, then for each term that is known).
- `[WHY]` `by` uses the facts named and no others, and definitions only behind `opening`. So the text says on what a step rests, and a new theorem in a library changes no old proof. Three things need no name:
  an element of a class is a set, the axioms for {x | p}, and the laws of equality.
- `[WHY]` The work is limited by a count and not by time: a file is accepted or refused in the same way on each machine.
- `[WHY]` In a scheme a letter P may stand for a formula with any variable. So no new variable is free for a bound x there, only x itself, and only once; opening "for some x" waits until nothing else is left.
- `[WHY]` A new use of a scheme (`MKTDSSchemes.instance`) searches again, for the instance. The search sees the instance with the conditions of the using scheme, so it needs no record.
- `[WHY]` Regularity and other facts whose variable stands only below a quantifier cannot be matched: give the term, `regularity[complement(c)]`.
- Not built: induction, arithmetic, and unification of terms that contain class terms with other names of bound variables (use `extensionality`).
