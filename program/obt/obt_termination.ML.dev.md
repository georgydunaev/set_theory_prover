# obt_termination.ML: the termination checker of theory files

`./obelisk termination FILE.obt` (`--json`) says of every function that the file declares by computation rules, and of
every constant of it: `terminates`, `not known` with the reason, or `assumed`. It is an external tool (#8524): the type
checker of theory files does not call it, and no verdict and no exit code depends on the answers. Tests:
`tests/test_obt_termination.py`.

[WHY] Whether a function ends cannot be decided for every function, so `not known` is the answer by default and no
error. A function can end although the tool does not see it.

## The answers

- `terminates`: applied to closed arguments that are finished, the program that `obt_extract.ML` writes computes a finished value in
  finitely many steps. Finished: the arguments of the value, and theirs, can be computed to the end; so an input that is
  typed without end is not. An argument that binds names is a function: it is finished when it gives finished values for
  finished arguments. Nothing is claimed of terms with free variables, nor of the step limit of the type checker.
- `assumed`: a constant without a computation rule. It is an assumption, as an axiom is.
- A missing case that `obt_warnings.ML` finds stands beside the answer. [WHY] No function is called total: the search for
  missing cases does not find all of them (`obt_warnings.ML.dev.md`).

A proof needs all three: `(bad n) : False` is accepted when bad calls itself for ever, when a case is missing, and when it is assumed.
They are not enough: rules that end can contradict the other rules and axioms ("A constant whose rules may prove anything" in `obt_warnings.ML.dev.md`).

## Method

The equations are the computation rules, the abbreviations, and the proofs of theorems and schemas, of the file and of
the files it uses. An answer needs, in this order:

1. No left side looks at a computation: a function with premises below it, as `(f (g x))` with g a function. [WHY] An
   argument that g ignores need not be finished.
2. No right side mentions a premise that the left side takes from under a binder inside a form, such as `b` in
   `((fn (x : A) => (b x)) a)`. [WHY] A function kept in data can be applied to data that keeps it, which computes for
   ever without a function that calls itself: `(use (lam (x. (f x))) e) = (f e)` and `(use w w)` for `w = (lam (x. (use x x)))`.
   So the application of `Pi` is not known, and the recursion on `W` neither; whether they end is a question about the whole theory.
3. The functions it uses terminate.
4. Functions that call each other: the size-change principle (Lee, Jones, Ben-Amram 2001). An argument of a call is
   compared with the arguments of the left side: the same, or a part of one below forms only. If every chain of calls
   that repeats makes one argument smaller each time, there is no endless chain. This covers recursion on one of several
   arguments, on them in lexicographic order, and between several functions. Composing the calls stops after `limit` of them.

Why this is enough: suppose f does not give a finished value for finished arguments. The premises are then finished too, by 1 and
because the parts of a finished value are finished. The functions it uses do by 3, and a premise that is a function
does, since only arguments of the left side are applied, by 2. So some call of the group, with
finished arguments, does not either, also when it stands inside a function that is passed on. This goes on for ever, against 4.
This argument is on paper, and nobody else has read it.

## Not seen

- Recursion that ends for another reason: on the result of a function (`divide`, which subtracts), up to a limit, or when a condition is reached.
- Whether a type may take itself as an argument of a function in its forms. The tool does not need it, by 2; it would be needed to
  say more about functions kept in data.
