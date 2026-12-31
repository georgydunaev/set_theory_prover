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

## mktds_coded_reasons.ML: the reason `derived by`

- "d proves q, because d proves p1 and p2" is the most common step about coded theories. In Standard ML each of them needs a derivation written by hand (`Lam`, `App`, `Hyp`, `Classical` of `mktds_proof_codes.ML`). The search finds the derivation, and `derive` turns it into theorems of the pedestal.
- `[WHY]` It is a reason of its own and not a part of `by`: it works in the logic of the coded theory, not in that of MKTDS, and the text shows the reader where the one ends and the other begins.
- `[WHY]` It comes from a library (`MKTDSReader.add_reason`), because the reader stands below the definitions of coded proofs. A file that writes `derived by` uses that library. Later libraries can add reasons in the same way, say for equations of PA.
- `[WHY]` The search is complete for classical propositional logic: it uses an assumption only when it ends with the goal, and else assumes the negation of the goal. A sequence of assumptions and goal that repeats is left. So "no consequence" in a refusal is a fact, unless the work limit is reached, which has a message of its own.
