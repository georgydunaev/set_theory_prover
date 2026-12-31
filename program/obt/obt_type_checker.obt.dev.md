# obt_type_checker.obt: the type checker and the extractor of theory files as a theory file

The same type checker as `obt_type_checker.ML`, the same extractor as `obt_extract.ML` and the same search for left sides that a
program cannot decide as `obt_left_sides.ML`, written with the rules of a theory file, so that
`./obelisk extract` makes it a program (plan: `docs/want/SELF_HOSTING_PLAN.md`, tickets with label
`self-hosting`). `tests/test_obt_type_checker_obt.py` compares the extracted program with
`obt_type_checker.ML` on random terms (`occurs`, `same`, `subst`, `show`, `instantiate`), and on the tokens
and blocks of every `.obt` file directly in `program/obt`, `program/obt/std` and `examples/obt` (`whole_files`) and of texts with errors. The files of
`texts/` are not compared.
`tests/test_obt_type_checker_verdicts.py` compares the verdicts of `checkBlocks` on the same files,
this one too, and on theories with faults (one for each kind of message, the step limit too).
`tests/test_obt_fixpoint.py` compares the programs that the two extractors write: from this file (the
fixpoint), from the other files of these folders, and from texts that are refused or easy to get wrong. It also compares the messages of
`leftProblems` and `ObtLeftSides.problems` on all these files and on rules with and without a problem.

## What is there

All of `obt_type_checker.ML`, in its order: the data, `occurs`, `same`, `subst`; numbers and characters,
`tokenize` and `read`; the state and the errors, `show`, `instantiate`; the rules at work (`match`
... `solve`, one block); the declarations and `checkBlocks`. Then `obt_extract.ML` without `programOf` (the program of one entry):
`(extract n (read text) vs)` is the program `n` of a text, with the labelled terms `vs`, or an error.
Last `obt_left_sides.ML`, with the functions of `obt_warnings.ML` that it uses: `(leftProblems bs)` gives the messages
about the blocks `bs`, of all their definitions (`ObtLeftSides.problems []`).
[WHY] One file: the program of the fixpoint needs `read`, and reads one text.

`programs/check.obt` and `programs/compile.obt` use this file and add a `main`: the type checker and the translation to SML as
executables that read a theory file from their input (`./obelisk compile program/obt/programs/check.obt -o check`).
`compile.obt` refuses the rules that `leftProblems` finds. For this it checks the file without its proofs, and it leaves out the blocks that the
type checker rejects: it does not report these, but it may refuse a rule in them or one that needs them.
They read one text and open no file. `programs/check_after.obt` checks a file with `use` lines: it reads the used files, whose
statements it takes without their proofs as `obt_files.ML` does, then the byte 28 and the file. `python3 tools/check_with_obt.py` writes
this input and compares the verdicts with those of the Standard ML checker. Outside of the self-hosted part are following `use` lines, writing
out notation and completing left-out arguments; that file says what a mistake there can do.
`tests/test_obt_programs.py` compares them with `obt_type_checker.ML`, `obt_extract.ML` and `obt_left_sides.ML`, on this file too.

## Choices

- A name, a message and a program text are a `String` of `UChar8` bytes, as a string literal and as in
  `std/string.obt`; `cat` puts two together. Only `tokenize` works on codes: `codes` gives the list of the
  codes of the bytes of the text, and `fromCodes` the `String` of the codes of a word.
- A list has its type as first argument, `(cons String h t)`, as every introduction rule of a theory
  file names its parameters.
- Functions are constants with computation rules (`Const`); functions that call each other are
  joined by `and` in one block. Nothing checks that the rules end.
- A computation that would be a `let` in SML is a helper constant whose rule takes the pair apart,
  such as `withSym`. The counter for new names is an argument and a result (`subst s c t` gives the
  term and the new counter), where `obt_type_checker.ML` has a reference.
- A new name is the name up to `%`, then `%`, then the counter in decimal, as in `obt_type_checker.ML`.
- `same` pairs the bound names of the two sides instead of putting one new name for both: the same
  answer, and no counter.
- No rule is a catch-all: a rule `(f t u) = false` after the rules for equal forms would also apply
  to terms with variables, which later become equal, and the rules would contradict each other. Each
  pair of different forms has its own rule.
- The rules of a symbol are found through an index (`Index`, `rulesOf`), as in `obt_type_checker.ML`, but in a plain search
  tree: [WHY] the rules that balance a red-black tree overlap, so as equations they would contradict each other. `Theory` has only
  the indexes, and no list of all rules and theorems besides, for the reason that stands there.
- `State` counts the steps that are left, not those done: [WHY] a program that is extracted computes an abbreviation such as
  `stepLimit` at every use, so a comparison with it at every step cost a tenth of all calls.
- `tokenize` is one chain of `ite` over the first character, in the order of the cases of
  `tokenize` in `obt_type_checker.ML`; marks of several characters are tried before marks of one.
- The reader passes on: each function of `read` in `obt_type_checker.ML` takes the tokens and a
  function `k`, and gives what it has read and the tokens after it to `k`, where `obt_type_checker.ML`
  changes a reference. `val x = f () ... ` becomes `(f ... (x. ts1. ...))`, so the steps, and with
  them the error messages, come in the same order. A check that raises an error after reading
  (`distinctNames`, the order of sections) is a constant `...Then` with the rest as an argument.
- The words and messages of the reader are abbreviations (`abbrevTerm tColon ...`) with the text in
  a comment, so that the rules can be read.
- `eqNat`, `lt`, `minus`, `plus`, `andb`, `ite`, `bitValue`, `shiftIn`, `ord8`, `bitOf`, `below`, `chr8`,
  `eqBytes`, `eqName`, `orb`, `bytesLt`, `nameLt`, `codesBytes`, `fromCodes` and `charString` have exactly the rules that `obt_extract.ML` recognizes, so the extracted
  program computes numbers on unbounded integers, and bytes, the equality and order of names and the string of a word on machine values (`obt_extract.ML.dev.md`).
- The checks pass on: every function that may fail or count steps takes the state `s` (the
  counter of new names, the steps and the memory, the references of `obt_type_checker.ML`), a function `k` for its
  value and the state after it, and a function `h` for an error (`obtError`, `unsolved`) and the
  state after it. An error keeps the state, as a caught exception keeps the references. A handler
  is a constant that says which errors it catches: `recover` (ObtError, unless the steps are at
  the limit), `onError` (ObtError), `onUnsolved` (Unsolved).
- The functions that `binders` gives in `obt_type_checker.ML` are data here (`Under`), applied by
  `underApply`; the references `state` and `stuck` of `solve` are arguments and results.
- The memory of `infer` is the third part of the state `s`, the list of `obt_type_checker.ML` as a value, so an error keeps
  it as well. `recall` and `remember` find and drop the same entries on both sides: the steps depend on it.
- The steps are counted where `obt_type_checker.ML` counts them, in the same order, so that a theorem
  gives up at the same step. The limit is written with `times10`:
  as a numeral it would be 100000 nested `succ`, and checking it would itself take as many steps.
- A new name differs from the one `obt_type_checker.ML` makes (the counter differs); names are shown up
  to `%`, so the verdicts are the same.
- A function of the extraction that writes a text takes the text `r` that comes after it, and puts its
  own in front: appending to the end would copy the text at every level of a term.
- The tests of a left side are written to a list, the last one first, which also says which premises
  are bound; `obt_extract.ML` has a reference for them. `(bad w)` in the list stands for the
  `ExtractError w` of `obt_extract.ML`, and `defsBad` looks for the first one, in the order in which
  `obt_extract.ML` would raise it, before any text is written.
- The names that are defined, with the uses of their arguments (`Use`), are a search tree (`Tree`), where
  `obt_extract.ML` looks through a list: every symbol of the file is looked up.
- The groups of functions: `functions` holds the names that are called and not written yet, where `obt_extract.ML` compares
  the numbers of the functions. The groups are the same.
- `quoted` writes a name as it is: a name that `read` gives needs no escape in an SML string.
- The rules `patterns` are read from their text, as in `obt_extract.ML`; a change of the rules there
  is made here too (the fixpoint test fails otherwise).
- `blocks` is `checkFrom` of `obt_type_checker.ML`: it gives the theory and the verdicts to `k`. `checkBlocks` keeps the verdicts,
  `leftProblems` the theory.
- `inner` of `obt_left_sides.ML` gives a function that puts another term in the place of an argument. Here it is a term with the premise
  `%` in that place (`lHole`), and what is put there is part of the solution (`Known`).
- `agree` takes an error of the comparison, the step limit too, for "not equal", and counts its steps from 0, as in `obt_left_sides.ML`.
- `isPattern` asks for a step `(bad w)` in the tests of the left side, where `obt_left_sides.ML` makes the clause and catches the error.
