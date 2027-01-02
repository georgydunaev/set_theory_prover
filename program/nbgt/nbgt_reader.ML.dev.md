# program/nbgt/nbgt_reader.ML: theorems of NBGT as text

`theorems.nbgt` holds the theorems of NBGT with proofs in natural deduction. The reader builds each proof with the rules of
`NBGTDeduction` (`nbgt_deduction.ML`), so what comes out is a Hilbert proof whose steps `NBGTPedestal` has checked. It is not
trusted: a wrong reader can refuse a proof, or prove another formula than the text says, but no formula that is not derivable.

- The language, line by line: `docs/reference/syntaxes/nbgt_file_syntax.tex`, "Proofs in natural deduction".
- The grammar: `docs/reference/syntaxes/grammars/nbgt.peg`. Formulas have the signs and the parentheses of the generated
  file `NBGT.nbgt`, so a statement reads the same in both. The proofs differ: there each line is a Hilbert step.
- An abbreviation is its meaning: a proof may use `isEmpty(a)` as `forall x. ~(x in a)`, with `h[x]`.
- [WHY] The language is NBGT's own. BASE has another one (`../base/base_reader.ML.dev.md`), because the systems share no code
  and each has its own proof language (operator, 2026-12-30).
- A comment `# == Title` begins a section of the outline, and one directly above a theorem is shown there with it.
- A name of a hypothesis hides no other name: a name that is taken is refused.
- A refusal names the line on which the refused line of the proof begins.

Test: `tests/test_nbgt_reader.py`.
