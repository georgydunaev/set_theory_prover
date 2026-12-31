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

## What is proved

`mktd3_checker_correct.obt`, theorem `checker_correct`: for every text `input`, each line of `(main input)` before `end` or an error is right by the
rules of MKTD3, after the lines before it (`Reported` in `mktd3_machine_correct.obt`):

- `axiom`: the name is new and the type is a type;
- `theorem`: also, the proof has the type that is printed;
- `define` and `dataTerm`: also, the definition has this type;
- `member` and `pairMember`: the same for the function that says what the elements are, and the guard holds.

What "has the type" means is written down in `mktd3_rules.obt`: `Same` is equality by computation, `HasType` the types, `Small` the small types.
Check: `./obelisk check program/obt/checkers/mktd3_checker_correct.obt`, 3 seconds. `tests/test_mktd3_checker_correct.py` also makes mistakes in the
checker, one at a time, and sees that the proof then fails.

The machine is proved for every system that asks something besides these rules (`Q` in `Reported`); MKTD3 asks nothing. MKTD2 asks its strict rules:
`mktd2_checker.obt.dev.md`, "What is proved".

What the theorem does not say:

- That the program does what the theory file says, as for BASE: `base_checker.obt.dev.md`, "What is proved".
- That MKTD3 is consistent, or that the rules in `mktd3_rules.obt` are those of the pedestal. They are written so that the two can be read side by side, but
  differ in this: `Same` compares terms without asking for their types, and a term gets every type that is equal to one of its types, without
  the demand that this is a type. So `HasType` allows more than the pedestal. The checker keeps the stronger condition, but nothing is proved about it.
- That the guard is right: `Reported` repeats the tests `failsForClass` and `isLeastInductive` and does not say what they mean.
- That every right proof is accepted.

The proof goes by induction on the number `left` (see "Rules"): `mktd3_equality_correct.obt` for `whnf`, `unfold` and `conv`,
`mktd3_typing_correct.obt` for `infer`, `check` and `smallLevel` at once, `mktd3_machine_correct.obt` for the instructions.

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
- **Every computation ends.** The functions that compute take a number `left`, which goes down with each step inward, from `depth`, a million. At 0 a
  term is refused. [WHY] A function that never ends for some term has no value in the theory file, and nothing could be proved about it.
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
  expect. The rules refuse such a term anyway (`given3` and the like). Only `made` has no value for some lists, so the warnings of `./obelisk compile`
  about it are expected.
- `conv` has a rule with one premise twice; why the warning about it is expected: `base_checker.obt.dev.md`, "Choices".
- `firstDefinitions` takes the text that is typed: [WHY] at `before` in `proof_words.obt`.

## Evidence

The whole library, 1,009 entries with the first definitions. The verdicts of the prover and the checker are the same for about 500 random changes in
proofs, statements and definitions, and for about 170 judgments that the tests of the pedestal ask for (`tests/mktd3_checker_cases.ML`). A
proof: see "What is proved".
