# repetitions.ML

The repeated patterns of a theory (decision `mktd3/no-repetition`). `tools/repetitions.py` runs it on
the `.nbg` library of MKTD3 (`mktd3/theories/nbg_repetitions.ML`, `docs/generated/MKTD3_REPETITIONS.txt`)
and on a theory file (`obt/obt_repetitions.ML`, `docs/generated/<FILE>_OBT_REPETITIONS.txt`).

## Invariants

- A view gives the node of a term: none for a variable, else a key, its own symbols and its children.
  The key leaves out the names of binders, so a pattern is a subterm with its variables, bound and
  free, and the names of its binders abstracted.
- Both views read the terms as the files write them: an abbreviation used by its name is an instance
  and no repetition. The `.nbg` view (`NbgTermLayer.sourceTerms`) reads an abbreviation's body as
  `fn (params) => body`, a theorem's statement and written proof separately; a proof `by` a tactic has
  no written term there. A theory file has the proofs of the tactics, as stage 1 writes them.
- In the `.nbg` view an application is one node, its head and all its arguments, so a partial
  application is no pattern of its own; it counts no symbol. In a theory file a symbol with its
  arguments is one node; a premise variable with arguments counts no symbol.
- Listed: every pattern of `minSymbols` (6) or more symbols occurring twice or more, except one whose
  every occurrence is a direct part of the same listed larger pattern, which naming the larger one
  removes. Rows are ordered by symbols times (occurrences - 1), the most text first.
- Equal patterns get one number from their key and the numbers of their children, so the run is
  linear in the size of the theory; the table is portable SML (no `HashArray`, no `ListMergeSort`) and
  local to one report.
