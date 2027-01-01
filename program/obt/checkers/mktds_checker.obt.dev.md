# mktds_checker.obt: the proof checker of MKTDS as a theory file

`python3 tools/check_mktds_in_obt.py [DIR]` compiles the checker, writes the definitions, axioms and recorded proofs of MKTDS for it, and
compares what it prints with those of `MKTDSPedestal`; about half a minute.
Test: `tests/test_mktds_checker.py`. How a checker reads a proof, and why it does so with stacks and numbers: `base_checker.obt.dev.md`.

The checker prints a line for each entry: `define` with the arguments and the body, `axiom`, `theorem`, and `scheme` for a theorem with
metavariables, with its side conditions after `if`. After the last entry it prints `end`. At the first step that breaks a rule
it prints `error: ...` and stops.

## What is checked

The system MKTDS: the pedestal's definitions, the 12 axioms, and the theorem schemes and theorems of `mktds_system_theorems.ML`; and, by a command of
its own, the library of selector proofs with them.

### The library of selector proofs, in parts

`python3 tools/check_mktds_library_in_obt.py` checks all theorems of `mktds_theorems.ML`. Test with one library file: `tests/test_mktds_library_checker.py`.

Measured on 1 January 2027 (commit 5602fa2c), on a machine with 4 processors and 16 GB of memory: all 289 theorem schemes and theorems are accepted. The
library makes 165 million steps of the pedestal, of which the theorems need 118 million, in 134 parts with 3.2 GB of text. It takes 74 minutes, of it 8 for the
first loading, with four checkers at a time (4.3 hours of processor time together; at most 206 seconds for one part). Memory: 5.5 GB for the export and
1.3 GB for each checker. The parts took 11,880 theorems from each other. Because of the time the command is in no gate:
run it after a change of the checker, the pedestal or the export, or before saying that the whole library is checked. `--upto` checks one library file with what it uses.
`--only NAME ...` checks some theorems with all that their proofs use.

After that run 29 theorems came, on the remark after Proposition 1 of the article (the first is `program_for_sigma`), in new library files; no file with proofs that was there before
changed, nor the checker. They were checked by themselves, with all that their proofs use, on 1 January 2027 (commit 7ebed5ac): all accepted, 81 million steps
in 89 parts, 56 minutes after the first loading. So each of the 318 theorem schemes and theorems of that commit is accepted, in two runs. A complete run
needs 180 million steps now, about two hours by the times above.

[WHY] In parts, because the record of all steps does not fit into memory. How it goes (`program/mktds/mktds_proof_parts.ML`):

- The library is loaded twice. The first loading notes for each step only its premises. From them follows which steps the theorems need, where a part
  ends (with a library file if there are enough steps, else after a million) and which theorems a later part uses. The second loading writes the parts.
- A theorem that a later part uses is proved in its part under the name `step_N`, with its hypotheses as premises, and stands in the later part as an
  axiom with this name.
- The checker is not changed and knows nothing of parts. The tool accepts an axiom `step_N` only if the checker printed the same line, except for its first word,
  as a theorem or a scheme in a part before. It also asks that a definition or an axiom of MKTDS is the same line in every part, that a later part has all
  of those before it, and that the theorems are those of the pedestal. So the parts together are one proof, and besides the checker only this comparison
  (`Parts` in the tool) has to be trusted for that; the export has not.

## What is proved

`mktds_checker_correct.obt`, theorem `checker_correct`: for every text `input`, each line of `(main input)` before `end` or an error is right by the rules
of MKTDS, over the primitive symbols and the lines before it (`Reported`):

- `axiom`: the name is new, and the formula and its conditions are well-formed;
- `theorem` and `scheme`: the name is new, and the formula follows without hypotheses, in each instance that satisfies the printed conditions;
- `define`: the name is new, the body is well-formed, and what is free in it is one of the arguments, which are different.

"Follows" is the type `Theorem` in `mktds_rules.obt`, with one constructor for each rule of the pedestal; "well-formed" is `Formed`.
Check: `./obelisk check program/obt/checkers/mktds_checker_correct.obt`, 3 seconds. `tests/test_mktds_checker_correct.py` also makes 19 mistakes in the
checker, one at a time, and sees that the proof then fails.

What the theorem does not say:

- That the program does what the theory file says, as for BASE: `base_checker.obt.dev.md`, "What is proved".
- That MKTDS is consistent, or that the rules in `mktds_rules.obt` are those of the pedestal. They are written so that the two can be read side by side.
- That the side conditions are right. The rules name the functions of the checker that decide them (`leftOf`, with `rest`), that put a term for a variable
  (`put`, `evaluate`), that make an instance (`instance`, `instanceConds`), and that write a condition as a formula (`statement`), and nothing is proved about what these
  functions do. A mistake in one of them is a mistake in the claim too.
- That every right proof is accepted.

The proof: `mktds_laws.obt` has the tests of equality, `mktds_rules_correct.obt` a theorem for each rule, `mktds_checker_correct.obt` the instructions.
[WHY] What is kept under a number is used again after more names are added. So it is claimed from the start for every later signature (`Lasting`), and
`Theorem` needs no rule that says so.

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
- **The first definitions** (`firstDefinitions`) are in the checker: `isSet`, of which rules speak, and what `statement` needs. No text can give these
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
- One warning of `./obelisk compile` is expected, about the two rules of `sameTm`: `mktd1a_checker.obt.dev.md`, "Choices".
- A rule takes the stack and the formulas apart with a few small functions (`onItem`, `onNode`, `onCons`, `onNil`) and abbreviations made of them
  (`popProof`, `withTwo`). So each function has one rule for each constructor, and no last rule for all the rest, which as an equation would contradict
  the others. `./obelisk termination` sees that every function ends.
- The first definitions are a text (`firstDefinitions`), as in the checker of MKTD3, so that the checker tests them too.

## Evidence

All entries of the system. The checker and the pedestal agree on about 2,000 random applications of the rules, with and without metavariables, of
which more than 300 are refused (`tests/mktds_checker_cases.ML`). What is proved: see there.
