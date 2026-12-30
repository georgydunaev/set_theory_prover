# base_checker.obt: the proof checker of BASE as a theory file

`python3 tools/check_base_in_obt.py [DIR]` compiles the checker, writes all recorded proofs of BASE for it, and compares what it
prints with the axioms and theorems of `BasePedestal`; about a minute, of it 15 seconds for the checker.
Test: `tests/test_base_checker.py`. Plan for the other provers: `docs/want/SELF_HOSTING_PLAN.md`.

The checker reads the text of proofs and prints a line for each theorem: its name and the formula that was proved,
computed by the rules, never copied from the text. After the last proof it prints `end`. At the first
step that breaks a rule it prints `error: ...` and stops.

## What has to be trusted

- this file: the language, the axioms, the rules, `showForm`, and that `theorem` prints a sequent without hypotheses only;
- that the program computes what the rules of the file say: `obt_extract.ML` or `compile.obt`, `obt_runtime.ML`, the SML compiler.

Not the SML of BASE, `base_recorder.ML`, `base_proof_words.ML`: they only find the proofs. That the axioms and the printed theorems are those
of BASE is compared by the tool, as text. Nothing is proved about the checker in the theory file yet.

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
