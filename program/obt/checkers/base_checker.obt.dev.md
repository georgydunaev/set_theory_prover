# base_checker.obt: the proof checker of BASE as a theory file

`python3 tools/check_base_in_obt.py [DIR]` compiles the checker, writes all recorded proofs of BASE for it, and compares what it
prints with the axioms and theorems of `BasePedestal`; about a minute, of it 15 seconds for the checker.
Tests: `tests/test_base_checker.py`, `tests/test_base_checker_correct.py`. Plan for the other provers: `docs/want/SELF_HOSTING_PLAN.md`.

The checker reads the text of proofs and prints a line for each theorem: its name and the formula that was proved,
computed by the rules, never copied from the text. After the last proof it prints `end`. At the first
step that breaks a rule it prints `error: ...` and stops.

## What has to be trusted

- this file: the language, the axioms, the rules, `showForm`, and that `theorem` prints a sequent without hypotheses only;
- that the program computes what the rules of the file say: `obt_extract.ML` or `compile.obt`, `obt_runtime.ML`, the SML compiler.

Not the SML of BASE, `base_recorder.ML`, `base_proof_words.ML`: they only find the proofs. That the axioms and the printed theorems are those
of BASE is compared by the tool, as text.

The part of the file that has to be read is smaller since the checker is proved correct, next section: the language, the axioms, how
terms and formulas are put into one another, and `showForm`. The rules with hypotheses, the test of equality and the machine need no trust.

## What is proved

`base_checker_correct.obt`, theorem `checker_correct`: for every text `input`, `(main input)` consists of a line for each theorem, and then `end` or
an error. Each line is a name and `(showForm p)`, and there is a proof of `p` by the five rules of `BasePedestal` alone, without hypotheses
(`Theorem` in `base_rules.obt`). So the theorem contains the deduction theorem, which `base_rules.v` proves for the rules in Rocq.
Check: `./obelisk check program/obt/checkers/base_checker_correct.obt`, 5 seconds. `tests/test_base_checker_correct.py` also makes mistakes in the checker, one at a
time, and sees that the proof then fails.

What it does not say:

- that the compiled program computes what the rules of the file say;
- that BASE is consistent, or that its axioms are those one wants;
- that a text of an error is of a certain form: nothing after `error:` may be read as a theorem;
- that a printed line can be read in one way only. A name may contain a parenthesis, and nothing is proved about such names;
- that every correct proof is accepted. The recorded proofs are, as the tool shows.

| File | Subject |
|---|---|
| `../std/bool_laws.obt` | what the tests `eqNat`, `lt`, `eqString` and the function `ite` say |
| `proof_words_laws.obt` | tables, stacks, the store; for every checker |
| `base_syntax_laws.obt` | equality of formulas; closed formulas stay closed |
| `base_axioms_closed.obt` | the axioms are closed. A changed axiom has to be changed there too |
| `base_rules.obt` | the claim: the five rules |
| `base_deduction_laws.obt` | `weakening_law`, `frege_law`, `quantifier_law`: these schemas follow for all closed formulas by the rules, with new names for metavariables |
| `base_deduction_theorem.obt` | hypotheses, and generalisation under them |
| `base_checker_correct.obt` | each rule and each instruction |

[WHY] The proofs use elimination rules of the types of the checker, such as `form_rec`, and no functions that call themselves: `./obelisk termination` does not see that
`run` ends (each instruction hands on a shorter list of words), and the proof about `run` is by induction on this list, so it does not rest on it.

## Rules

Those of `BasePedestal`, with two differences.

- A proof may have hypotheses: `assume` and `impI` are rules, `impE` is modus ponens and `allI` generalisation under
  hypotheses. [WHY] `BasePedestal` has theorems only, and `BaseDeduction` expands each use of a hypothesis into axioms:
  1.3 million steps for the library, 66,000 nodes here. The deduction theorem, that nothing new becomes provable, is
  proved for these rules in `base_rules.v`. Condition: the name of `allI` is in no hypothesis. `instTerm` and `instMeta` take a
  proof without hypotheses only.
- `choice` is a constructor, where `BaseLanguage` has a list of function symbols with one entry.

`impE` and the hypotheses compare formulas; bound names do not exist (numbers count the binders), as in BASE.

## Text of a proof

Words between blanks. A word that begins with `'` is a name, one that begins with a digit a number; both are arguments of the next
instruction, which has to use all of them. Every other word is an instruction. It takes what it needs from three stacks,
of terms, formulas and proofs, and puts its result there. In the table the latest element is on the right.

| Instruction | Takes | Gives |
|---|---|---|
| `'x free`, `n bound` | | a term |
| `choice`; `class` | a term; a formula | a term |
| `bot`; `in`, `eq` | nothing; two terms | a formula |
| `imp`; `all` | two formulas; one | a formula |
| `'m n meta` | n terms | a formula |
| `'a axiom` | | the axiom a |
| `assume` | a formula p | p from p |
| `impI` | a formula p, a proof of q | p --> q, without the hypothesis p |
| `impE` | a proof of p --> q, a proof of p | q |
| `'x allI` | a proof of p | all x. p |
| `'x instTerm` | a term t, a proof | the proof for t in place of x |
| `'m 'x1 ... 'xk instMeta` | a formula, a proof | the proof with the formula about x1 ... xk in place of m |
| `n keepTerm`, `n keepForm`, `n keepProof` | the latest one, which stays | keeps it under n |
| `n term`, `n form`, `n proof` | | what was kept under n |
| `'a theorem` | a proof | prints its line |

[WHY] Stacks and numbers: an intermediate result that is used once needs no name and is forgotten at once, and what is
used twice is written once. All proofs of BASE take 1 MB.

## Choices

- `sameForm` has a rule with one premise twice, which the runtime compares by `ObtRuntime.same`; it knows equal parts by
  their place in memory. The warning of `./obelisk compile` about its two rules is expected: they agree, because `(eqForm p p)` is true.
- A function of the machine gives the rest of the output, not a new state: an error then ends the output, and no
  instruction needs a rule for "state or error".
- `Store` is a tree over the digits of a number: `keep` numbers come in order, and a search tree would become a list.
