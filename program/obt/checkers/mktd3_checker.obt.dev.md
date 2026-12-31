# mktd3_checker.obt: the proof checker of MKTD3 as a theory file

`python3 tools/check_mktd3_in_obt.py [DIR]` compiles the checker, writes the definitions, axioms and proofs of the MKTD3 library for it,
and compares what it prints with the same entries written from the records; about 20 seconds, of it 4 for the checker.
The language, the rules and the machine are in `mktd3_proofs.obt`, which `mktd2_checker.obt` uses too; `mktd3_checker.obt` has only `main`.
Test: `tests/test_mktd3_checker.py`. How a checker reads a proof, and why it does so with stacks and numbers: `base_checker.obt.dev.md`.

The checker prints a line for each entry: `axiom` and `theorem` with the name and the type, `define`, `member` and `pairMember` with the
name, the type and the definition. After the last entry it prints `end`. At the first entry that breaks a rule it prints `error: ...`
and stops.

## What has to be trusted

- `mktd3_proofs.obt` and `mktd3_checker.obt`: the terms, the rules of the types, `conv`, the guard of definitions, `show`;
- that the program computes what the rules of the file say, as for BASE.

Not the SML of MKTD3 and not `mktd3_proof_words.ML`. The tool compares the printed text with the records. The axioms of the library are entries like
any other: the checker prints them, and whoever reads the output decides about them.

## Rules

Those of `program/mktd3/pedestal/dependent_typechecker.ML`, the liberal ones. The strict rules of MKTD2: `mktd2_checker.obt.dev.md`. Differences:

- **Variables are numbers**, the number of binders in between. [WHY] No renaming, no names that are taken for each other. The holes of the
  prover that came from names (#8100, #316) cannot be written here.
- **One signature.** Entries are read in order, each name is new, and a citation is a constant with its statement. The rules of the
  prover for several contexts (`declared`, `recordTypesUsed`, `wasDeclared`) have nothing to do here.
- **Equality by computation** goes by weak head normal forms: roots first, then the parts, then one definition at each root
  is unfolded. The prover computes both terms completely first. The equations are the same: functions, `let`, recursors, `false_elim` of
  `false_intro`, functions and pairs by their parts, `succ` of a number.
- **The limit** is 400 unfoldings on one path, not a number of steps. Without one, `c in c` for `c = {z | z in z}` would be unfolded for ever.
  Reaching it means that two terms are not found equal, so it only refuses.
- A `plain` definition is a closed term and may be unfolded without its arguments.
- `fst` and `snd` always have their argument.
- The guard compares the definition of omega and the two sides of `isSet a and m = a` as they are written.

The definitions that the guard relies on (`isSet`, `Or`, `DOPair` with its parts, `Succ`, `isIndClass`) are in the checker, as text that is
read, checked and printed before the entries (`firstDefinitions`). [WHY] A text that defined `isSet` by `True` would pass the guard with
Russell's class. No entry can take their names.

## Text of a proof

Words as in `base_checker.obt.dev.md`. There is one stack, of terms and types, because a proof is a term.

| Instruction | Takes | Gives |
|---|---|---|
| `n bound`, `'c const`, `n lit`, `n large`, `n small` | | a variable, a constant, a number, LargeType n, SmallType n |
| `Prop`, `SetSort`, `Class`, `Nat` | | the type |
| `pi`, `sigma`, `lam` | a type, a body below one binder | the type or the function |
| `let` | a type, a term, a body | let x : type = term in body |
| `app` | a function, an argument | the application |
| `id`, `sum`, `tree`, `w`, `list` | the parts, as in `DependentSyntax` | the type |
| `pair`, `refl`, `succ`, `inl`, `inr`, `leaf`, `branch`, `sup`, `nil`, `cons` | the parts | the element |
| `fst`, `snd`, `transport`, `nat_rec`, `sum_rec`, `tree_rec`, `w_rec`, `list_rec` | the parts, what is taken apart last | the value |
| `n keepTerm`, `n term` | | as in BASE; the first definitions use the numbers from 0 up |
| `'c axiom` | a type | the symbol c |
| `'c define` | a type, a term | c, which is the term |
| `'c dataTerm` | the same | the same; only MKTD2 needs the difference (`mktd2_checker.obt.dev.md`) |
| `'c member` | the type of c, a function of z and the arguments of c | c, with z in c exactly if the value holds |
| `'c pairMember` | the same with x and y for z | the same for the pair (x, y) |
| `'c theorem` | a statement, a proof | the symbol c |

## Choices

- A term has ten constructors: types, their elements and recursors have a name and a list of parts. [WHY] With a constructor for each of the 31
  forms, comparing two terms alone needs hundreds of rules. `arity` makes sure that no term has other parts than its rules
  expect; so the warnings of `./obelisk compile` that no rule fits for some lists are expected.
- `conv` has a rule with one premise twice; why the warning about it is expected: `base_checker.obt.dev.md`, "Choices".
- `firstDefinitions` takes the text that is typed: [WHY] at `before` in `mktd3_proofs.obt`.

## Evidence

The whole library, 1,009 entries with the first definitions. The verdicts of the prover and the checker are the same for about 500 random changes in
proofs, statements and definitions, and for about 170 judgments that the tests of the pedestal ask for (`tests/mktd3_checker_cases.ML`). Nothing is
proved about the checker in the theory file yet.
