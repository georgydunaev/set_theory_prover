# repetitions.ML

The repeated patterns of the `.nbg` library of MKTD3 (decision `mktd3/no-repetition`, #8441). Run by
`tools/mktd3_repetitions.py`, which writes `docs/generated/MKTD3_REPETITIONS.txt`.

## Invariants

- It reads the terms as the files write them (`NbgTermLayer.sourceTerms`): an abbreviation is a name,
  not its body, so its use is an instance and no repetition. An abbreviation's body is read as
  `fn (params) => body`, a theorem's statement and written proof separately; a proof `by` a tactic has
  no written term.
- A pattern is a subterm with its variables, bound and free, and the names of its binders
  abstracted; an application is one node, its head and all its arguments, so a partial application is
  no pattern of its own. Its symbols are its constants and term formers (binders, `Id`, pairs, and so
  on); a variable and an application count none.
- Listed: every pattern of `minSymbols` (6) or more symbols occurring twice or more, except one whose
  every occurrence is a direct part of the same listed larger pattern, which naming the larger one
  removes. Rows are ordered by symbols times (occurrences - 1), the most text first.
- Equal patterns get one number from their shape and the numbers of their children, so the run is
  linear in the size of the library; the table is portable SML (no `HashArray`, no `ListMergeSort`).
