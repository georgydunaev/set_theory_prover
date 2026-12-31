# nbgt_checker.obt: the proof checker of NBGT as a theory file

`python3 tools/check_nbgt_in_obt.py [DIR]` compiles the checker, writes the recorded proofs of NBGT for it, and compares what it prints with
the axioms and theorems of `NBGTPedestal`; under 10 seconds. Test: `tests/test_nbgt_checker.py`. How a checker reads a proof, and why it does so
with stacks and numbers: `base_checker.obt.dev.md`.

The checker prints a line for each theorem: its name and the formula that was proved. After the last proof it prints `end`. At the first
step that breaks a rule it prints `error: ...` and stops.

## What has to be trusted

- this file: the language with its 14 function symbols, the 24 axioms, the rules, `show`;
- that the program computes what the rules of the file say, as for BASE.

Not the SML of NBGT and not `nbgt_proof_words.ML`. The tool compares the axioms and theorems as text with those of the pedestal.

## What is proved

`nbgt_checker_correct.obt`, theorem `checker_correct`: for every text `input`, `(main input)` consists of a line for each theorem, and then `end` or
an error. Each line is a name and `(show p)`, and there is a proof of `p` by the rules of `NBGTPedestal` (`Theorem` in `nbgt_rules.obt`).
Check: `./obelisk check program/obt/checkers/nbgt_checker_correct.obt`, 3 seconds. `tests/test_nbgt_checker_correct.py` also makes mistakes in the
checker, one at a time, and sees that the proof then fails. What it does not say is the same as for BASE: `base_checker.obt.dev.md`, "What is proved".

The proof is shorter than that for BASE, because the checker has the rules of the pedestal and no hypotheses. It says that every element of the stack
and the store that counts as proved has a proof (`Good`), and follows the instructions one after the other.

## Rules

Those of `NBGTPedestal`, each as it is there: seven axiom schemas of logic, modus ponens, generalisation. A proof has no hypotheses. [WHY] Not natural
deduction as for the other provers: the 8 theorems of NBGT take 8,453 steps of the pedestal, few enough to be written as they are.

Bound variables are numbers and free ones names, as in the pedestal. `wellFormed` is asked at each schema about what the text gives: every variable has
its quantifier, every symbol its arity.

## Text of a proof

Words as in `base_checker.obt.dev.md`. There is one stack, of terms, formulas and proofs, and it is empty after each theorem.

| Instruction | Takes | Gives |
|---|---|---|
| `n bound`, `'x free` | | a term |
| `n 'f app` | n terms | f applied to them |
| `bot`; `in`, `eq`; `imp`; `all` | nothing; two terms; two formulas; one | a formula |
| `'a axiom` | | the axiom a |
| `weakening`, `quantified_implication` with `'x`, `frege`, `double_negation` | two, two, three formulas, one | the instance |
| `'x instantiation` | a formula, a term | (all x. p) --> p with t for x |
| `refl` | a term | t = t |
| `'x leibniz` | a formula, two terms | s = t --> (p with s for x --> p with t for x) |
| `mp` | a proof of p --> q, a proof of p | q |
| `'x gen` | a proof of p | all x. p |
| `n keep`, `n ref` | | as in BASE |
| `'a theorem` | a proof | prints its line |

## Choices

- The axioms are written with names, as in the pedestal, so that the two can be read side by side. A definition such as `isTight` has parameters like
  `%u`, which no axiom uses as a name.
- `sameTm` has a rule with one premise twice; why the warning about it is expected: `base_checker.obt.dev.md`, "Choices".

## Evidence

All 24 axioms and 8 theorems. The checker and the pedestal agree on random applications of the rules, more than 300 that are accepted and more than 100 that are
refused (`tests/nbgt_checker_cases.ML`). A proof: see "What is proved".
