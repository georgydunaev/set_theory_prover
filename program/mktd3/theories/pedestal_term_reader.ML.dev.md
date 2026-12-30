# pedestal_term_reader.ML

The term layer of `.mktd3` files of the theory MKTD3 (PLAN 11 step 4, #8422; decision `mktd3/two-stages`).
Its declarations state theorems in the concrete syntax of `DependentSyntax.Term`, read by
`theory_reader.ML` with its abbreviations (several names in one binder group, several groups,
applications of several arguments).

The grammar is `docs/reference/syntaxes/grammars/mktd3.peg`, explained in `docs/reference/syntaxes/mktd3_file_syntax.tex`;
`tests/test_file_syntaxes.py` runs it on every file. A change of the syntax changes the grammar too.

Comments: `#` to the end of the line and `(* ... *)`. The library: `library.mktd3`, which uses the last
file of a chain in which each file uses the one before it, in the order of checking; shared
abbreviations: `prelude.mktd3`.

`VerifiedTheorems` (`program/mktd3/library/verified_theorems.ML`) reads `library.mktd3` when it is loaded,
without checking; `VerifiedTheorems.verifyAll` and `tools/verify_pedestals.sh` check every theorem.

## Invariants

- Not trusted: the layer reads text and runs searches; `checkEntries` checks each statement's sort
  and each proof with `DependentTypeChecker` in the context of the constants and theorems before it.
- `by TACTIC N` runs the library's search with depth N: `classEquation` on a statement
  `Pi (x ... : Class) -> (Id Class lhs rhs)`, `routine` on the whole statement. The proof is the term
  the search returns, so it is the same term the SML record has when the record used the same search.
  It cites named theorems of `logic.mktd3`, `set_axioms.mktd3` and `membership.mktd3` for its repeated steps
  (`LibraryBase.citeOrIntro`, `citeInclusion`), so these come before the first theorem proved by a search and
  are not proved by one.
- An abbreviation is declared with what its body is (decision `mktd3/no-repetition`): `abbrevType` a
  type (its type is a universe), `abbrevFm` a formula (its type is `Prop`), `abbrevPrf` a proof (its
  type is a formula), `abbrevTerm` a class or another object. An `abbrevPrf` states its statement and an `abbrevTerm` its
  type, as `.obt` needs them (a `Schema` has its statement); the other two state none. `checkAbbreviation`
  checks the parameters' types and the body with the parameters at those types, against the stated type, in the context of the
  constants and theorems before it, and refuses a body of another kind; `VerifiedTheorems` runs the
  check for the whole library when it is loaded, and `checkEntries` runs it in stage 1.
- A definition (decision `mktd3/definitions`) adds a symbol that conversion unfolds: `definition` makes the
  symbol with its arguments equal to the body, `member definition` makes `z in (NAME ...)` equal to it, `z`
  being the last parameter, and `pair definition` does so for `DOPair x y`, the last two parameters. `DependentTypeChecker.define` checks it and adds it while the file is read, so a
  body uses earlier symbols only. Reading the file again gives the same definition and adds nothing. A
  definition's name is new, and no later constant or theorem has it.
- `discouraged NAME : REASON use A B allowed C D;` labels a definition, constant or theorem whose use in new proofs is
  discouraged (`program/shared/libs/discouraged_usage.ML`; decision `systems/discouraged-usage`). `allowed` names the proofs
  that may use it besides those of `use`; only `unchecked` and `demonstration` may do without `use`. The reader checks the
  label by itself and returns it as the entry `Discouraged`; no check of a theorem depends on it.
  `tests/discouraged_usage_mktd3.ML` checks that the names exist and compares the label with
  `VerifiedTheorems.citations`. `subsetSource` leaves the labels out, so `MKTD2.mktd2` has none.
- `type NAME;` says where the declaration of a type stands (decision `systems/type-declarations`). It has no meaning for the
  pedestal, whose types are built in: `readEntries` skips it, and `library_to_obt.ML` copies the block of `mktd3_types.obt` to that
  place of `MKTD3.obt`, refusing an unknown name and a second place. `subsetSource` leaves it out.
- An abbreviation is replaced by its body, with its arguments for its parameters, before the pedestal
  sees a term; a use gives at least as many arguments as it has parameters, and further ones are
  applied to the result. A body is expanded when it is defined, so it may use earlier
  abbreviations; a name is defined once.
- `(typed T e)` is the ascription of the layer, `let val asT : T = e in asT end`, and no abbreviation:
  `T` may be a type or a formula, which no one kind of parameter covers.
- Expansion is hereditary: a parameter whose argument is `fn (x : A) => phi` and which the body
  applies, as `(P t)`, gives `phi` with `t` for `x`, so expansion leaves no new redex. A binder of
  the body takes the name of the binder of the family argument the body applies to it, so
  `(Exists Class (fn (a : Class) => phi))` binds `a`, as its author wrote it; it keeps its own name
  where that name would capture, and a binder that would capture a free variable of an argument is
  renamed.
- A statement or proof may leave out its outermost parentheses; more than one top-level item is read
  as one parenthesised term, and a `let ... end` is one term.
- `use` paths are taken from the directory of the using file; a file is read once; a cycle is an error.
- The files hold only term-layer declarations: `proof_expression_reader.ML` does not read them, and the
  layer does not read class-layer declarations.
- A theorem's number (`id` of `TheoremRecord`) is its position in the library, counted from 1.
