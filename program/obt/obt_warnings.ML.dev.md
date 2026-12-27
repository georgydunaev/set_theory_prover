# obt_warnings.ML: warnings about the rules of a theory file

`./obelisk compile FILE.obt` prints them after the verdicts (`warning`, in `--json` the list `warnings`);
`run`, `extract` and `compile -o` print them to stderr. Only a file without a rejected block is
searched. A used file is searched when it is compiled itself. No verdict and no exit code depends on them: a missing case can
be intended, and the theorems hold under the equations of the file. Tests: `tests/test_obt_warnings.py`.

## A dead rule: `Introduction 3 can never be used: nothing determines B in (excluded_middle A)`

A parameter of a `Type` block is a premise of each of its rules. When a rule is used, a premise is found from the term,
for a typing also from the expected type, and from the types of the premises already found. A premise that none of these
mentions is never found, so every use of the rule fails with "cannot find B". Remedy: put the rule in a block without that
parameter, or put the parameters on the single rules.

A computation rule of a `Const` block is looked at too: in `(r : I) (s : I) |- (hcom r r) = ...` nothing determines `s`.

[WHY] The verdict PASS does not show it: a rule that no theorem uses is never tried.

No warning when a premise is mentioned only where the checker cannot solve for it, as `P` in `(P (f x))`.

## A missing case: `no computation rule fits (f (succ n))`

For every constant of the file with a computation rule whose left side begins with it. The method is the usual one for
pattern matching: take the first argument that a rule looks at, go through the introduction forms of its type (of
the used files too), and repeat with the rules that fit. The warning names the first case found, for each constant.

An argument that the type determines, `Nat` in `(cons Nat h t)`, is no case. A case counts only when its
arguments certainly have elements: `(inl Empty Nat a)` is not missed.

No warning, though a case may be missing:

- What the analysis does not understand counts as a pattern that fits everything: a premise that occurs twice (unless
  the type determines one of the places), a function, a binder, a term of a type that is not analysed.
- A type is analysed when it has introduction rules, each gives `(T A B)` with parameters only, and no
  form computes. So `Id`, a type with an index such as `(Vec n)`, a type that computes and a type without introduction rules are not.
- A constant that is a function, with rules about `(f x)` as an application, has no rule that begins with it.
- An eliminator of a `Type` block is not looked at.

## Two rules: `Computation 1 and 2 both fit (f n) and may disagree: 0 and 1`

For every two rules of `Computation` sections with the same symbol at the root, one of them at least of this file. Their left
sides are unified, and there is a warning when all of these hold:

- the two right sides are then not the same term;
- the type checker applies both rules to the common term (their premises hold);
- the type checker does not find the two results equal, and they have no common form after computing everything in them.

[WHY] "may": the results can be equal in a way that this comparison does not find, for instance when computing does not end.

Not found: rules that fit one term only after something in it is computed, a rule that fits an argument inside
another left side, a rule of a `Uniqueness` section, and left sides whose unifier is not found (a premise with parameters is
solved only where its arguments are different bound names).

## Not looked at

Whether a function ends: `obt_termination.ML.dev.md`.
