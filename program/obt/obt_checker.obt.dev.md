# obt_checker.obt: the checker of theory files as a theory file

The same checker as `obt_checker.ML`, written with the rules of a theory file, so that
`./obelisk extract` makes it a program (plan: `docs/want/SELF_HOSTING_PLAN.md`, tickets with label
`self-hosting`). `tests/test_obt_checker_obt.py` compares the extracted program with
`obt_checker.ML` on random terms, and the tokens of every `.obt` file of the repository and of
texts with errors.

## What is there

The data (`Tm` and `Arg`, `Premise`, `Rule`, `Block`, as the datatypes of `obt_checker.ML`), truth
values, names, and on terms `occurs`, `same` and `subst`; numbers and characters, and `tokenize`
(tokens `Word`, `Num`, `Mark` with line numbers, or an error as `Result`); and `read`, the blocks of
a text or its error message. Matching, computation and the checks are still to be written (#8453).

## Choices

- A name is the list of the codes of its characters; a list has its type as first argument,
  `(cons Nat h t)`, as every introduction rule of a theory file names its parameters.
- Functions are constants with computation rules (`Const`); functions that call each other are
  joined by `and` in one block. Nothing checks that the rules end.
- A computation that would be a `let` in SML is a helper constant whose rule takes the pair apart,
  such as `withSym`. The counter for new names is an argument and a result (`subst s c t` gives the
  term and the new counter), where `obt_checker.ML` has a reference.
- A new name is the name up to `%`, then `%`, then the counter as one code; `obt_checker.ML` writes
  the counter in decimal. Names are shown only up to `%`, so messages are the same.
- `same` pairs the bound names of the two sides instead of putting one new name for both: the same
  answer, and no counter.
- No rule is a catch-all: a rule `(f t u) = false` after the rules for equal forms would also apply
  to terms with variables, which later become equal, and the rules would contradict each other. Each
  pair of different forms has its own rule.
- `tokenize` is one chain of `ite` over the first character, in the order of the cases of
  `tokenize` in `obt_checker.ML`; marks of several characters are tried before marks of one.
- The reader passes on: each function of `read` in `obt_checker.ML` takes the tokens and a
  function `k`, and gives what it has read and the tokens after it to `k`, where `obt_checker.ML`
  changes a reference. `val x = f () ... ` becomes `(f ... (x. ts1. ...))`, so the steps, and with
  them the error messages, come in the same order. A check that raises an error after reading
  (`distinctNames`, the order of sections) is a constant `...Then` with the rest as an argument.
- The words and messages of the reader are abbreviations (`abbrevTerm tColon ...`) with the text in
  a comment, so that the rules can be read.
- Numbers are compared by their rules (`eqNat`, `lt`), one `succ` at a time; this is what makes the
  extracted tokenizer slow on large files. A typed translation (step 5 of the plan) removes it.
