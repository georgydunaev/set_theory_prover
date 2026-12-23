# obt_extract_typed.ML: theory files as SML programs with SML types (experiment, #8455)

`obt/obt_extract.ML` writes programs on one type of values, `ObtRuntime.V`. This experiment writes SML types
where the file has them. `./obelisk` does not use it. The measurements and what follows from them are in ticket #8455.

    python3 program/experiments/obt_extract_typed.py program/obt/programs/check.obt -o check [--universal] [--rules-one-by-one] [--selectors-called]

It also prints every definition without an SML type, with the reason. `tests/test_obt_extract_typed.py` compares the values
with those of `obt_extract.ML`, and the verdicts with those of `obt_type_checker.ML`.

## Measuring

Three things make these programs differ from those of `obt_extract.ML`: the types, the tree of cases and the selectors in
place. Each can be switched off; `obt_extract_universal.ML` writes the programs without types, with or without the other
two. `obt_extract_measure.py` builds the combinations and runs them in turn:

    flock /botworkspace/testing/poly.lock python3 program/experiments/obt_extract_measure.py build program/obt/programs/check.obt FOLDER
    flock /botworkspace/testing/poly.lock python3 program/experiments/obt_extract_measure.py run FOLDER program/obt/obt_type_checker.obt

`conversions/by_eliminators.obt` and `conversions/by_rules.obt` are one program written twice, to measure the conversions below:
its functions on lists use an eliminator, which has no SML type, or rules of their own. No program in the repository that has a `main`
needs a conversion.

## Design

- **Types come from the file.** A Type block formed from types alone, whose introduction forms all give `(T A B)` with
  names for A and B, is an SML datatype; the typing rule of a function gives its SML type. A type that depends on a
  value, an indexed type (`Id`), a universe and a family of types have none. SML infers and checks the types again:
  a mistake here is refused by SML, not computed.
- **Lazy, as before.** An argument of type A is an `A Th`: `Now v`, or `Later`, computed when a rule looks at it, and once.
  `delay`, `once` and `forceTail` mean what they mean in `obt_runtime.ML`. A constructor holds `Th`s, so a list may
  not end. The rules of a function are one tree of cases (`tree`, off with `--rules-one-by-one`) that looks at the arguments
  in the order in which `obt_extract.ML` does.
- **A type argument is dropped if no rule looks at it.** On a left side it must be a name of its own, or repeat
  what the type already says (`Nat` in `(cons Nat h t)` for a `(List Nat)`). `(code Nat) = 1` looks at it; so does a
  function that hands its type argument on to `code`.
- **What has no SML type stays in V.** Such a definition, with all that it needs, is written by `ObtExtract` to the structure
  `Universal`. A typed function that calls it passes the types as values and converts the arguments and the value
  (`to_T`, `from_T`), each when it is looked at. [WHY] `Universal` has its own copies of what it needs, so it
  never calls the typed part and there is one kind of conversion only.
- **A converted value remembers what it came from** (`Foreign`, `Converted`), and that is what goes back. [WHY] A loop that hands
  a list to such a function and gets it back would add one conversion for every step, and take quadratic time. A value that is a
  function (a premise that binds names) does not remember it.
- **Numbers.** A `Nat` is `IntInf.int` (decision `mktd3/number-types`), a byte and a string are as in `obt_runtime.ML`, if the
  file declares these types as `ObtExtractTyped.standard` says; declared in another way, they stay in V.
- **Selectors in place** (`inline`, off with `--selectors-called`). A function such as `ite` or `andb`, which looks at one argument and gives
  another one, is written as a `case` where it is called, so its branches are not made as functions first. No argument
  is computed that was not computed before.
- **Groups.** Functions that call one another are one `fun ... and`, each group after those it calls: inside a group
  SML gives a function one type, and `ite` is needed for many.

## Differences from obt_extract.ML

- A typed function to whose arguments no rule applies stops with `Stuck`; in V the value is the symbol with its arguments.
  Constants without computation rules (axioms), and all that reaches one, therefore stay in V.
- A function that calls itself, through its group, for another type than its own (polymorphic recursion) is refused by SML.
- `main` must have an SML type, `String` to `String`.
