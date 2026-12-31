# obt_extract_typed.ML: theory files as SML programs with SML types

`./obelisk run` and `./obelisk compile -o PROGRAM` write `main` of a theory file this way, on `obt_typed_runtime.ML`. If anything
that `main` needs has no SML type, the whole program is written by `obt_extract.ML`, on one type for all values, and `compile` says why:

    note: the program is several times slower than one with SML types: main: the type Pi

`./obelisk extract` always uses `obt_extract.ML`, because it computes terms of any type. What the types gain: `docs/want/plans/PLAN_19_FASTER_PROGRAMS.md`.

`obt_extract_typed.obt` is the same translation as a theory file, and `programs/compile.obt` is its program. Both must write the same
text, character by character, and give the same reasons. `tests/test_obt_extract_typed.py` compares them on every file of the repository that has a
`main`, compares the printed values with those of `obt_extract.ML`, and holds one file for each reason.

## Design

- **All or nothing.** [WHY] An earlier form mixed both kinds of values in one program and converted between them. One rule without a typed form
  then made a whole checker slower than without types, and the conversions were the hardest part to trust.
- **Types come from the file.** A Type block formed from types alone is an SML datatype; the typing rule of a function gives its SML type.
  SML infers and checks the types again: many mistakes of the translation are refused by the SML compiler, not computed.
- **A type argument is dropped**, on a left side too: `(f A (nil Nat))` with another type than `A` is refused by the type checker.
- **Constructors are named by symbol and number of arguments** (`C_entry'2`), and found by both. [WHY] Two types may use one name.
- **Lazy, as `obt_extract.ML`.** An argument is a cell that is computed when a rule looks at it, and once. A constructor holds cells, so a list may not end.
- **No cell where none is needed.** `ite`, `andb` and `orb`, if declared in the usual way, become `if`, `andalso` and `orelse`. An argument that
  the called function looks at before all else is computed before the call. [WHY] It would be computed at once anyway, so the order stays, and a program that ends still ends.
- **One premise twice in a rule**, `(sameTm t t) = true`, compares two values: `sameTh`, with a function `same_T` for each type that needs one. Two equal cells are
  equal at once, without a look at their values.
- **Numbers, truth values, bytes, strings, lists** are SML values if the file declares them in the usual way (`standard`, `ObtExtract.patterns`).
- **A constant is computed once**, when it is first wanted, and its value is kept (`remembered`), if it is a group of its own. [WHY] A function without
  arguments, such as a table that other functions search, would be computed again at every use.
- **Groups.** Functions that call one another are one `fun ... and ...`, after those that they call. Inside a group SML gives a function one type.

## What has no typed form

A rule that looks at a type (`(code Nat) = 1`); a family of types, such as the result of `list_rec`; `Pi` and other types formed from families; a constant
without computation rules (an axiom); a function that calls itself for another type; a comparison of values of any type; `true`, `Nat`, lists or strings
declared in another way; a `main` that is no function from `String` to `String`.

## Difference from obt_extract.ML

A function to whose arguments no rule applies stops the program with `Stuck`. On one type, the value is the symbol with its arguments, and
the program stops when something looks at it. So the message can differ, not a printed value.
