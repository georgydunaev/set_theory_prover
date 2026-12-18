# nbg_term_layer.ML

The term layer of `.nbg` files of the theory MKTD3 (PLAN 11 step 4, #8422; decision `mktd3/two-stages`).
Its declarations state theorems in the concrete syntax of `DependentSyntax.Term`, read by
`theory_reader.ML` with its abbreviations (several names in one binder group, several groups,
applications of several arguments).

```
file     ::= "theory" "MKTD3" ";" { decl }
decl     ::= "use" STRING ";"
           | ("section" | "subsection") STRING ";"
           | "constant" NAME ":" TERM ";"
           | "term" "theorem" NAME ":" TERM (":=" TERM | "by" TACTIC NUMBER) ";"
TACTIC   ::= "classEquation" | "routine"
```

Comments: `#` to the end of the line and `(* ... *)`. Example: `class_algebra.nbg`.

Check a file against the SML records of the same names (from `program/`):

```
OBELISK_NBG=mktd3/theories/class_algebra.nbg poly -q --maxheap 3300 --use mktd3/theories/check_nbg_term_layer.ML
```

## Invariants

- Not trusted: the layer reads text and runs searches; `checkEntries` checks each statement's sort
  and each proof with `DependentTypeChecker` in the context of the constants and theorems before it.
- `by TACTIC N` runs the library's search with depth N: `classEquation` on a statement
  `Pi (x ... : Class) -> (Id Class lhs rhs)`, `routine` on the whole statement. The proof is the term
  the search returns, so it is the same term the SML record has when the record used the same search.
- A statement or proof may leave out its outermost parentheses; more than one top-level item is read
  as one parenthesised term.
- `use` paths are taken from the directory of the using file; a file is read once; a cycle is an error.
- The files hold only term-layer declarations: `nbg_surface_compiler.ML` does not read them, and the
  layer does not read class-layer declarations.
- While the SML records exist, `check_nbg_term_layer.ML` requires each theorem to equal the record of
  its name (statement and proof term), checked in the context of the first of them
  (`VerifiedTheorems.citationContext`).
