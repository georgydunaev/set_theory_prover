# mktds_checker.obt: the proof checker of MKTDS as a theory file

`python3 tools/check_mktds_in_obt.py [DIR]` compiles the checker, writes the definitions, axioms and recorded proofs of MKTDS for it, and
compares what it prints with those of `MKTDSPedestal`; about a minute, of it 25 seconds for the checker.
Test: `tests/test_mktds_checker.py`. How a checker reads a proof, and why it does so with stacks and numbers: `base_checker.obt.dev.md`.

The checker prints a line for each entry: `define` with the arguments and the body, `axiom`, `theorem`, and `scheme` for a theorem with
metavariables, with its side conditions after `if`. After the last entry it prints `end`. At the first step that breaks a rule
it prints `error: ...` and stops.

## What is checked

The system MKTDS: the pedestal's definitions, the 12 axioms, and the theorem schemes and theorems of `mktds_system_theorems.ML`. **Left out** is the
library of selector proofs (182 theorems, `mktds_theorems.ML`): its proofs make more than 43 million steps of the pedestal, against 0.6 million for
the system, and their record does not fit into 13 GB of memory. The checker knows all rules that they use; to check them, they
have to be exported in parts.

## What has to be trusted

- this file: the language, the side conditions, the rules, the first definitions, the formula of a side condition (`statement`), `show`;
- that the program computes what the rules of the file say, as for BASE.

Not the SML of MKTDS, `mktds_recorder.ML` or `mktds_proof_words.ML`. The axioms are entries like any other: the checker prints them, and whoever reads the
output decides about them. The tool compares definitions, axioms and theorems as text with those of the pedestal.

## Rules

Those of `MKTDSPedestal`, each as it is there, with names, metavariables and side conditions; why they are so: `mktds_pedestal.ML.dev.md`. [WHY] Not numbers for
bound variables, as in the other checkers: the side conditions and the schemes of MKTDS speak of names. Differences:

- **Well-formed by construction.** `node` asks for the number of bound variables, that they are different, and for the sorts of the arguments; the stack
  keeps terms and formulas apart. So no rule looks through a formula again, as `sort_of` does.
- **A metavariable is its name and its sort.** `P` for a term and `P` for a formula are two metavariables, where the pedestal refuses a theorem with both. An
  assignment gives its sort too, so an instance of the wrong sort does not exist; it is an assignment to another metavariable.
- **The first definitions** (`firstDeclarations`) are in the checker: `isSet`, of which rules speak, and what `statement` needs. No text can give these
  names another meaning.
- The members of `And` and `Or` are counted from 0.

## Text of a proof

Words as in `base_checker.obt.dev.md`. There is one stack, of terms, formulas, side conditions, assignments and proofs, and it is empty after each entry. A
variable x is written `'x`, a metavariable for a variable `'?x`.

| Instruction | Takes | Gives |
|---|---|---|
| `'x var`; `'M metaTerm`, `'P metaForm` | | a variable; a metavariable |
| `'x1 ... 'xk n 's node` | n terms and formulas | s applied to them, which binds x1 ... xk |
| `'x sub` | e, a term t | e with t for x, where e is not yet known |
| `'x 'y distinct`; `'x notFree`; `'x freeFor` | nothing; e; t and e | a side condition |
| `'x 'y putVar`; `'M put` | nothing; a term or formula | the assignment of the variable y, or of what is taken, to a metavariable |
| `n 'a instance` | n assignments | the instance of the axiom a |
| `'x1 ... 'xk 's definition` | | the sentence that defines s, with these bound variables |
| `assume`; `impI`, `notI` | a formula p; p and a proof | p from p; p --> q; not p |
| `impE`, `notE`, `iffI`, `exE`, `allSetE`, `allInE`, `exInE` | two proofs | as in the pedestal |
| `iffE1`, `iffE2`, `exUniqueE1` | a proof | |
| `'x allI`, `'x allSetI`; `'x allInI` | a proof; a class and a proof | |
| `allE`; `'x exI`; `'x exInI` | t and a proof; p, t and a proof; p and two proofs | |
| `'x exUniqueI`; `exUniqueE2` | p, t and two proofs; s, t and three proofs | |
| `n andI`; `i andE` | n proofs; a proof | the conjunction; its member i |
| `i n orI`; `n orE` | n formulas, a proof of the member i; r, a proof of the disjunction, n proofs of r | the disjunction; r |
| `n with_conditions`; `n instantiate` | n conditions and a proof; n assignments and a proof | the proof under these conditions too; its instance |
| `discharge` | a theorem and a proof | the proof without the conditions that the theorem states |
| `n keep`, `n ref` | | as in BASE |
| `'a1 ... 'ak 's define` | a term or formula | the symbol s with the arguments a1 ... ak |
| `'a axiom` | a formula and its conditions | the axiom a |
| `'a theorem` | a proof without hypotheses | prints its line |

## Choices

- A symbol is known by its name, also a primitive one, as in the pedestal. So there is one constructor for all formulas, and a rule asks for the symbol.
- `rest`, `holds`, `put`, `evaluate`, `assign`, `statement` have the names that they have in the pedestal, so that the two can be read side by side.
- The warnings of `./obelisk compile` are expected: `mktd1a_checker.obt.dev.md`, "Choices".
- About 65 functions end with a rule for everything that the rules before it do not fit. A program takes the first rule that fits, so it does what is meant.
  As equations of the theory file such rules contradict the ones before them. So before anything is proved about this
  checker, each of them has to become one rule for each constructor, as in `mktd2_checker.obt`.

## Evidence

All entries of the system. The checker and the pedestal agree on about 2,000 random applications of the rules, with and without metavariables, of
which more than 300 are refused (`tests/mktds_checker_cases.ML`). Nothing is proved about the checker in the theory file yet.
