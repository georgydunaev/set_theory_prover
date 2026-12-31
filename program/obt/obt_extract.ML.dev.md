# obt_extract.ML: a theory file as an SML program

`./obelisk extract FILE.obt [NAME] [-o OUT.sml]` checks the file, writes it as the SML structure
`Extracted` (on `obt_runtime.ML`), and with NAME computes the closed term NAME and prints its value.
Without `-o` and NAME it prints the structure. `-o` may not name the source, also not by a link.
With NAME, and for `main` in `./obelisk run` and `./obelisk compile -o PROGRAM`, the program holds only the
definitions that the entry needs (`ObtExtract.programOf`); without, all of the file (`ObtExtract.program`).
A file that the type checker rejects in any block is not extracted. `examples/obt/programs.obt` is an
example; `tests/test_obt_extract.py` tests that, for every theorem `(Id A t v)` of it that the
checker proves, the program gives `t` and `v` the same value.

`./obelisk run FILE.obt` runs `main` of a checked file in the terminal (`obt_console.ML`): `(main input)`
is the text that is printed, where `input` is the text that is typed, both a `String` (`std/string.obt`).
[WHY] An argument is computed when it is looked at, so the program prints as far as it can before it
reads a line; the theory file needs no input and output. `examples/obt/hello.obt` and
`examples/obt/calculator.obt` are examples (`tests/test_obt_run.py`).

## Translation

- Every computation rule (the Computation sections of Type and Const blocks) is a clause of the
  function of the symbol at the root of its left side, in the order of the file. A function tries
  its clauses in order; if none applies, the value is the symbol with its arguments, as for a symbol
  without computation rules (an introduction form, a type, an axiom).
- The rules of a symbol `f` are the branches of one function `s_f' (i, args)`: the value by the rules
  from number `i` on. A rule that does not apply calls it with the next number. [WHY] A list of the
  rules as functions would be made anew at every call. A function for each rule, or a local function
  for the rules after it, is not recursive: Poly/ML copies it into every place that calls it, the code
  grows exponentially with the number of rules, and compiling `obt_type_checker.obt` ran out of memory.
- An abbreviation, a theorem and a schema are functions of their parameters; their body is the value.
- Poly/ML and CakeML accept the same text (`program/experiments/cakeml/cakeml.dev.md` lists the common words): no function has several
  clauses, and the functions stand in groups `fun ... and ...`, each after those it calls (`ObtExtract.written`).
- A left side is a pattern: a premise binds the argument; a symbol tests the form of the argument,
  after computing it; an argument `(x1. ... xk. (m x1 ... xk))` binds `m` to a function of k
  arguments. A premise that occurs twice is a test that the two arguments are equal
  (`ObtRuntime.same`, which stops with `Stuck` on functions).
- A rule whose right side is one of its premises, such as `(ite A true a b) = a`, gives the value of
  that argument by `ObtRuntime.forceTail`. An argument that the rules of a function only give as their
  value (`Given` in `ObtExtract.usesOf`) is written with `once` and not `delay` where the function is
  called: it is computed by a tail call, which does not keep its value. [WHY] A program in passing style
  computes all that follows inside such an argument; keeping the value needs a frame for every one of
  them until the end, and checking `obt_type_checker.obt` with its own program ran out of memory. Every other
  argument may be shared, so its value is kept: computing it again at every use can take exponentially
  many steps. An argument with `once` is computed again only where a call to which no rule applies stays
  as a value and is taken apart several times.
- `programOf` takes the definitions that the entry reaches through the symbols of both sides of the
  rules and of the bodies, so that a function is recognized (below) as in the whole file. A definition that
  is not needed is not looked at: a left side that is no pattern is refused only where it is needed. A name
  with two definitions is always refused. The extractor of `obt_type_checker.obt` writes whole files only.
- An argument `(x. y. (k x y))` that only repeats the premise `k` is `k` itself, no new function (`ObtTypeChecker.direct`;
  the reader refuses a name bound twice). [WHY] A program in passing style hands `k` on so at every step.
- `(fn ...)` and application are symbols like any other: the computation rule of Pi makes the
  application of a `fn` compute.
- An argument is computed when a rule looks at its form, and once: [WHY] the type checker rewrites the
  outermost symbol first, and an argument that a rule never looks at may not end.
- An argument that is a value as it stands (`ObtExtract.isForm`: a number, a string literal, a symbol that no
  function computes, with its arguments) is written with `now`, not `delay`: there is nothing to compute.

## Refused, with an error that names the reason

- an argument on the left side that binds names its premise does not use, such as
  `(Eq_rec (y. e. (C y)) m h)` of `lean4.obt`: [WHY] whether a function ignores an argument cannot
  be tested on a value;
- a left side that is not a symbol, a variable in a pattern, a pattern under a binder;
- a name with two definitions;
- a left side that looks for a defined name, as `(f one)` with `abbrevTerm one : Nat := (succ 0)`: [WHY] the value of `one` is
  `(succ 0)`, so no value has the form `one`. Remedy: write the form itself;
- by `./obelisk extract`, `run` and `compile -o`: a left side for which the program would compute something else than the type
  checker (`obt_left_sides.ML`, next section).

## Left sides that a program cannot decide

The type checker of theory files looks at the premises of a rule and at terms that are not computed yet. The program looks at
computed arguments only. `ObtLeftSides.problems` finds the rules, among those the entry needs, for which this makes a difference:

- A rule for some types only, when the left side does not show the type: `(x : Nat) |- (f x) = 1` for a function
  `Const f (A : type) (x : A)`. The program would use it for `(f true)` too. Method: the most general term with the form of the left
  side is made from the typing rules of its symbols, and the type checker has to find it equal to the right side.
  Remedy: give `f` the type as an argument, `(f Nat x)`.
- An argument on the left side that another rule computes, when the rules for the result do not give the same: `(f (k n)) = (succ n)` with
  `(k 0) = 0`. The type checker uses the rule for `f` first, the program computes `(k 0)` first. Forms that compute
  are allowed when both ways give the same, such as the remainders `(s (s (s n))) = n`.

[WHY] The file is refused, and no other program is written: a value holds no types, and to look at a term before it is
computed would need another way to compute. The type checker accepts these files, and its verdict stays.

Not found: a rule of the second kind whose left side cannot be unified with the argument by `ObtWarnings.unify`, and a difference
that only a computed argument of a premise shows. `leftProblems` of `obt_type_checker.obt` is the same search, and
`program/obt/programs/compile.obt` refuses the same files with the same messages (`tests/test_obt_programs.py`).

## Differences from the type checker

- The premises of a rule are not looked at: [WHY] a value holds no types. For a closed term that the file checks
  the left side alone decides; a rule for which it does not is refused (above).
  A term of `values` that the file does not check may compute where the type checker would not.
- A theorem is computed. The type checker does not unfold a theorem, so `(double 4)` for a theorem
  `double` is 8 in the program, not in the type checker.
- Uniqueness rules are not used: they say when two terms are equal, not how a value is computed.
- The step limit of the type checker does not exist: a program can run for ever (a Const may have
  computation rules that do not end).
- A number is an unbounded integer in the program (`ObtRuntime.N`, `IntInf.int`), no machine value (decision `mktd3/number-types`): the notation gives `0` and `succ` a fixed
  meaning. `(succ t)` computes `t` at once.
- A symbol whose computation rules are, in this order and up to its own name and the names of the
  premises, those of equality, order, subtraction (with 0 for `m - n` when `n > m`), addition or
  multiplication of numbers (`ObtExtract.patterns`) computes on unbounded integers (`ObtRuntime.native`) when both
  arguments are numbers, and by its rules otherwise. [WHY] The rules fix the value on numbers, and they take
  a step for every `succ`. On every path these rules compute both arguments, the first first, and so
  does the program; only `(times 0 n) = 0` does not look at `n`, and there the program does not either.
  The rules of multiplication are those of `std/nat.obt`, `(times (succ m) n) = (plus n (times m n))`,
  where `plus` is recognized. `tests/test_obt_extract.py` compares the two on numbers and on other terms, with
  the same rules in another order, which are not recognized.
- Nothing is recognized in a file that gives a symbol of `ObtExtract.forms` (`0`, `succ`, `true`, ...)
  computation rules: [WHY] with `(succ (succ (succ n))) = n` the sum of 2 and 2 is 1 by the rules of `plus`.
- A byte and a string are machine values (decision `mktd3/native-bytes`): `ObtRuntime.B` holds
  the code of a `UChar8`, and `ObtRuntime.S` an SML string. A string literal is written as one `S`,
  unless the file gives one of its symbols (`implode`, `cons`, `nil`, `uchar8`, `b0`, `b1`) computation
  rules. A rule that looks at the form of a byte or a string gets it by `ObtRuntime.apart`, a string
  one byte at a time.
- `ord8` (the code of a byte), `chr8` (the byte of a code below 256), `eqString` (equality of
  strings) and `ltString` (their order, byte by byte) are recognized by their rules as well, in the form they have in `obt_type_checker.obt` (there
  `eqString` is `eqName` and `ltString` is `nameLt`). Their rules use other functions, so the patterns are a list: `'plus` in a
  pattern is a symbol recognized as `plus` by a pattern before it. `andb`, `orb`, `ite`, `bitValue`,
  `shiftIn`, `bitOf`, `below`, `eqBytes`, `ltBytes` and `append` are recognized only for that and compute by their rules.
- `eqString` and `ltString` look at the bytes in the order of the rules and stop at the first difference: [WHY] a
  string may be typed, or not end. Two strings found equal are kept as `S`.
  `tests/test_obt_extract.py` compares `ord8`, `chr8`, `eqString` and `ltString` with functions that are not
  recognized.
- `join` (two strings after one another) and `pack` (the string of a list of codes) of `std/sml.obt` give an `S` at once. Their rules look at both
  strings, and at all codes, before they give a value, so nothing is computed that the rules leave for later; `cat` and `fromCodes` may leave it.
  [WHY] A text that is made from many parts as lists of bytes is copied cell by cell for each part: the translated printer of NBGT took 38 seconds
  for all proof steps of its 8 theorems, and 3 seconds with this and with constants computed once.
- `fromCodes` (the string of a list of codes) and `charString` (that of one code) give an `S` if the codes are
  computed already, to the end of the list (`ObtRuntime.knownString`), and compute by their rules otherwise.
  [WHY] As a list of bytes a name takes many cells for every character, and the type checker keeps the names of the
  whole file. Computing the codes for this would wait for a list that is typed, or that does not end.

Nothing is proved about the translation; the evidence is the test above.
