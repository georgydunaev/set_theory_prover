# mktd1a_checker.obt: the proof checker of MKTD1A as a theory file

`python3 tools/check_mktd1a_in_obt.py [DIR]` compiles the checker, writes the definitions, axioms and theorems of the MKTD1A library for it,
and compares what it prints with the same entries written from the records: under three minutes, after the library is loaded.
Test: `tests/test_mktd1a_checker.py`. How a checker reads a proof, and why it does so with stacks and numbers: `base_checker.obt.dev.md`.

The checker prints a line for each entry: `definePred`, `defineClass`, `defineMember`, `axiom` and `theorem` with the name and the
formula, `primitive` with the operator. After the last entry it prints `end`. At the first step that breaks a rule it prints `error: ...` and
stops.

## What is checked

All named theorems (2,315 on 2026-12-31), from ten axioms: regularity, exponent, equal elements, heredity, the two halves of limitation of size,
pair set, omega is a set, Tarski's universes, and the definition of omega (why it is an axiom here: next section).

- **Codes of formulas** (`thm_code_of_variable_x`, `thm_code_of_no_self_member`, `thm_code_of_no_self_member_is_formula_code`): a formula in quotation
  marks is a tree, which stands for its code. `codeDef` is the rule `EncAx` of the pedestal, for a tree in place of code variables: a
  statement about all formulas is translated for each formula at which it is used.
- **Not in the language**, and in no theorem of the library: theories other than F and contexts in a statement.
- **Theorems about all formulas** (`thm_forall_at_class`, `thm_class_comprehension_at_class`, `thm_exists_via_epsilon`, `thm_forall_via_epsilon`) are
  proved for a `letter`, a symbol about which nothing is known, applied to the variables bound around it. Where the library uses such a
  theorem, its proof is repeated for the formula in question. In quotation marks the letter is the tree `(code 'letter (name 'phi))`: `letter` is no
  former, so `codeDef` says nothing about it (`thm_code_of_written_conjunction`, `thm_code_of_written_disjunction`).

## What is proved

`mktd1a_checker_correct.obt`, theorem `checker_correct`: for every text `input`, each line of `(main input)` before `end` or an error is right by the rules
of MKTD1A, over the lines before it (`Reported`):

- `theorem`: the name is new, and the formula follows without hypotheses;
- `axiom`: the name is new, and the formula is well-formed, without parameters, and has known symbols only;
- `definePred`, `defineClass`, `defineMember`: the names of the symbol and of the definition are new; the right side is well-formed, has known symbols only,
  so not the new one, and no variable but the arguments; for `defineMember` one member of the conjunction says that the element is a set;
- `primitive`: the name is new.

"Follows" is the type `Theorem` in `mktd1a_rules.obt`: natural deduction with lists of formulas as hypotheses. The checker compares hypotheses by their
numbers only and looks at a `limit` before it looks for a parameter; the proof shows that it never gives one number to two formulas, and that the limits are
right. "Well-formed" is `Formed`.
Check: `./obelisk check program/obt/checkers/mktd1a_checker_correct.obt`, 4 seconds. `tests/test_mktd1a_checker_correct.py` also makes 26 mistakes in the
checker, one at a time, and sees that the proof then fails.

What the theorem does not say:

- That the program does what the theory file says, as for BASE: `base_checker.obt.dev.md`, "What is proved".
- That MKTD1A is consistent, or that the rules in `mktd1a_rules.obt` prove the same as those of the pedestal. The pedestal has a sequent calculus, so the two
  cannot be compared rule by rule.
- That the functions of which the rules speak are right: `put`, `abstract`, `outer`, `closedAt`, `occurs`, `known`, `hasSetGuard`, and for codes `layout`. A mistake in one
  of them is a mistake in the claim too.
- That a symbol has the number of arguments of its definition. With another number it is a symbol about which nothing is known.
- That every right proof is accepted.

The proof: `mktd1a_laws.obt` has the tests of equality and the limits, `mktd1a_rules_correct.obt` a theorem for each rule, `mktd1a_checker_correct.obt` the instructions.

## What has to be trusted

- this file: the language, the rules, the guard of definitions, `show`;
- that the program computes what the rules of the file say, as for BASE;
- `assembled` in the tool, which puts the outputs of the 16 parts together. [WHY] The library is checked in parts, because that takes half
  the time. One run over the whole text gives the same: the checker accepted it on 2026-12-30, in three minutes.

Not the SML of MKTD1A and not `mktd1a_proof_words.ML`: it only finds the proofs, and the tool compares the statements as text. The axioms are entries
like any other: the checker prints them, and whoever reads the output decides about them.

## Rules

Natural deduction, where the pedestal has a sequent calculus with Hilbert axioms and names. [WHY] A sequent carries all its hypotheses through every
step; here a hypothesis is written once. How a proof is translated: `mktd1a_proof_words.ML`.

- **Variables are numbers**: `bound n` the number of binders in between, `param n` a class about which nothing is known. What the user of
  `allI` or `someE` has to observe is that the parameter is not in the hypotheses that are left, and for `someE` not in the formulas either.
- **Hypotheses have numbers**, which the checker gives. The same formula assumed twice makes two hypotheses.
- **`isSet` and `Eq`**: `classI` and `epsI` ask for `isSet`, and what `let`, `atMostOne`, `the` and `if` mean is said with `Eq`. So their definitions, and that of
  `Subclass`, are text in the checker, read before the entries (`firstDefinitions`). No entry can take their names.
- **Definitions** are formulas: a predicate and an operator by an equivalence or an equation, `defineMember` by `z in c x1 ... xn <-> p`. There one member of
  the conjunction p has to be `isSet z`, or c could be Russell's class. The pedestal has no such guard for omega, whose definition says `x is in every inductive class`:
  that implies that x is a set only if there is such a class. So omega is `primitive` and its definition an `axiom`.

- **Trees** are the only place where variables have names, because the code of a formula depends on them. `codeDef` says for a tree
  what it is, by the trees of its parts; no definition or axiom may speak of a tree. [WHY] So the trees could be defined one after the other when everything
  else is defined, and `codeDef` proves nothing new about the other classes.

## Text of a proof

Words as in `base_checker.obt.dev.md`. There is one stack, of formulas, classes and proofs, and it is empty after each entry.

| Instruction | Takes | Gives |
|---|---|---|
| `n bound`, `n param` | | a variable, a parameter |
| `in`; `n 'c pred`, `n 'c letter`, `n 'c op` | two classes; n classes | a formula; for `op` a class |
| `bot`, `top`, `not`, `implies`, `iff`; `n and`, `n or` | formulas | a formula |
| `all`, `some`, `atMostOne`, `exactlyOne` | a formula below one binder | a formula |
| `class`, `eps`, `epsClass`, `the` | a formula below one binder | a class |
| `let`, `subst` | a class, a formula below one binder | a formula |
| `if` | a formula, two classes | a class |
| `'x name`; `n 'f code` | nothing; n classes | a name; the tree with the former f (`formerNamed`), a class |
| `assume` | a formula p | p from p |
| `impI`, `notI` | a proof of q, or of `bot`; the hypothesis p | p --> q, not p |
| `impE`, `notE` | a proof of p --> q, or of not p; a proof of p | q, `bot` |
| `botE` | a proof of `bot`, a formula p | p |
| `n allI`; `allE` | a proof of p; a proof of all z. p and a class t | all z. p, with z for `param n`; p at t |
| `someI` | a proof of p at t, p, t | some z. p |
| `n someE` | a proof of q, the hypothesis p at `param n`, a proof of some z. p | q |
| `n andI`; `i andE` | n proofs; a proof of a conjunction | the conjunction; its member i, from 0 |
| `i orI` | a proof of the member i, the disjunction | the disjunction |
| `orE` | for each member a proof of q and the hypothesis, then the disjunction | q; if there is no member, one formula stands for the proofs |
| `iffI`; `iffE1`, `iffE2` | two proofs; one | the equivalence; one direction |
| `topI`; `excludedMiddle` | nothing; a formula p | `top`; p or not p |
| `classE`; `classI` | t in {z \| p}; t is a set, p at t, p | p at t; t in {z \| p} |
| `epsI`, `epsClassI` | some z. z is a set and p; some z. p | eps z. p in {z \| p}; p(\|epsClass z. p / z\|) |
| `letDef`, `substDef` | a formula below one binder, a class | what `let` or `subst` of them is equivalent to |
| `atMostOneDef`, `exactlyOneDef`, `theDef`; `ifDef` | the parts | what it is equivalent, or equal, to |
| `codeDef` | a tree | the tree is equal to the pair of its tag and its parts |
| `'c cite` | | the theorem, axiom or definition c |
| `n keep`, `n ref`; `forget` | | as in BASE; forgets all that was kept |
| `'c theorem`, `'c axiom` | a proof without hypotheses; a formula | the entry c |
| `'c 's n definePred`, `defineClass`, `defineMember` | the right side, below n binders (`defineMember`: n + 1) | the symbol s and its definition c |
| `'s primitive` | | the operator s |

A hypothesis is discharged by its own proof, `p from p`.

## Choices

- `sameTm` has a rule with one premise twice; why the warning about it is expected: `base_checker.obt.dev.md`, "Choices".
- A hypothesis has a `limit`, which is higher than the numbers of its parameters: `isNewFor` then rarely has to look into it.
- `firstDefinitions` takes the text that is typed: [WHY] at `before` in `proof_words.obt`.

## Evidence

The library, as above. For `codeDef` the test compares the equation of each of the 27 formers with the one that the pedestal states.
The test has a proof for each rule, and a text for each condition that has to be refused. Of about 500 random and randomly changed
proofs, what the checker accepts is looked up in a small model (`tests/mktd1a_model.py`): two sets, four classes, where all rules and definitions
hold. Four wrong checkers were tried, each without one condition of `allI`, `someE` or `classI`: the model showed a false theorem of each. A comparison with the
verdicts of the pedestal, as for BASE and MKTD3, is not made, because its proofs have another form. What is proved: see there.
