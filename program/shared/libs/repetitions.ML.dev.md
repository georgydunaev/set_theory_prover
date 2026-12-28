# repetitions.ML

The repeated patterns of a theory (decision `mktd3/no-repetition`). `tools/repetitions.py` runs it on
the `.mktd3` library of MKTD3 (`mktd3/theories/nbg_repetitions.ML`, `docs/generated/MKTD3_REPETITIONS.txt`)
and on a theory file (`obt/obt_repetitions.ML`, `docs/generated/<FILE>_OBT_REPETITIONS.txt`).

Its proof form (#8450) lists the repeated proof fragments: `Repetitions.fragments` with a test of
which nodes count, in two sections, the fragments in two or more declarations first, then those
repeated inside one. Views: the `.mktd3` proofs (`NbgRepetitions.proofReport`,
`docs/generated/MKTD3_PROOF_REPETITIONS.txt`) and the proof certificates of the MKTD1A named theorems
(`mktd1/site/mktd1_proof_repetitions.ML`, `docs/generated/MKTD1A_PROOF_REPETITIONS.txt`).

## Invariants

- A view gives the node of a term: none for a variable, else a key, its own symbols and its children.
  The key leaves out the names of binders, so a pattern is a subterm with its variables, bound and
  free, and the names of its binders abstracted.
- Both views read the terms as the files write them: an abbreviation used by its name is an instance
  and no repetition. The `.mktd3` view (`PedestalTermReader.sourceTerms`) reads an abbreviation's body as
  `fn (params) => body`, a theorem's statement and written proof separately; a proof `by` a tactic has
  no written term there. A theory file has the proofs of the tactics, as stage 1 writes them.
- In the `.mktd3` view an application is one node, its head and all its arguments, so a partial
  application is no pattern of its own; it counts no symbol. In a theory file a symbol with its
  arguments is one node; a premise variable with arguments counts no symbol.
- Listed: every pattern of `minSymbols` (6) or more symbols occurring twice or more, except one whose
  every occurrence is a part of the same listed larger pattern, at any depth, which naming the larger one
  removes. Rows are ordered by symbols times (occurrences - 1), the most text first.
- Equal patterns get one number from their key and the numbers of their children, so the run is
  linear in the size of the theory; the table is portable SML (no `HashArray`, no `ListMergeSort`) and
  local to one report.
- In the proof form only a counted node is a row, and a pattern's parent is its nearest counted
  enclosing pattern, so a fragment inside a cast inside a listed fragment is not listed again. The
  plain report counts every node, which gives the rows it gave before.
- `.mktd3` proof view: a node is a proof when its type is a formula, read from the binder type of a
  variable and the type of a constant (the signature `LibraryBase.globalTheoremContext`, the
  `constant` declarations, the theorem statements; an `abbrevPrf` is a proof, the other abbreviations
  are not): a type that ends, after its Pi binders, in a sort or a data type (`Prop`, `Class`, `Nat`,
  ...) gives a class, formula, predicate or datum. A cast `typed T e` is no row. The theorems of one
  statement compare the statements with abbreviations expanded, up to the names of bound variables.
- MKTD1A view: a node is a rule of a proof certificate, keyed by its constructor and the name of a
  citation, definition, derived rule or encoded axiom; formulas, terms and variables are left out, so
  a fragment is a derivation up to its instance. A proof tree over `maxNodes` nodes is left out and
  named.
