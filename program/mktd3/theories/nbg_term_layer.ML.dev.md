# nbg_term_layer.ML

The term layer of `.nbg` files of the theory MKTD3 (PLAN 11 step 4, #8422; decision `mktd3/two-stages`).
Its declarations state theorems in the concrete syntax of `DependentSyntax.Term`, read by
`theory_reader.ML` with its abbreviations (several names in one binder group, several groups,
applications of several arguments).

```
file     ::= "theory" "MKTD3" ";" { decl }
decl     ::= "use" STRING ";"
           | ("section" | "subsection") STRING ";"
           | "abbreviation" NAME { "(" NAME { NAME } ":" TERM ")" } ":=" TERM ";"
           | "constant" NAME ":" TERM ";"
           | "term" "theorem" NAME ":" TERM (":=" TERM | "by" TACTIC NUMBER) ";"
TACTIC   ::= "classEquation" | "routine"
```

Comments: `#` to the end of the line and `(* ... *)`. The library: `library.nbg`, which uses the last
file of a chain in which each file uses the one before it, in the order of checking; shared
abbreviations: `prelude.nbg`.

`VerifiedTheorems` (`program/mktd3/library/verified_theorems.ML`) reads `library.nbg` when it is loaded,
without checking; `VerifiedTheorems.verifyAll` and `tools/verify_kernels.sh` check every theorem.

## Invariants

- Not trusted: the layer reads text and runs searches; `checkEntries` checks each statement's sort
  and each proof with `DependentTypeChecker` in the context of the constants and theorems before it.
- `by TACTIC N` runs the library's search with depth N: `classEquation` on a statement
  `Pi (x ... : Class) -> (Id Class lhs rhs)`, `routine` on the whole statement. The proof is the term
  the search returns, so it is the same term the SML record has when the record used the same search.
- An abbreviation is replaced by its body, with its arguments for its parameters, before the kernel
  sees a term; a use gives at least as many arguments as it has parameters, and further ones are
  applied to the result. The types of the parameters are read, not checked; the kernel checks each
  expansion where it is used. A body is expanded when it is defined, so it may use earlier
  abbreviations; a name is defined once.
- Expansion is hereditary: a parameter whose argument is `fn (x : A) => phi` and which the body
  applies, as `(P t)`, gives `phi` with `t` for `x`, so expansion leaves no new redex. A binder of
  the body that would capture a free variable of an argument is renamed; the binder's own name comes
  from the body, so `(Exists Class (fn (Y : Class) => phi))` binds `x`, as `prelude.nbg` writes it.
- A statement or proof may leave out its outermost parentheses; more than one top-level item is read
  as one parenthesised term, and a `let ... end` is one term.
- `use` paths are taken from the directory of the using file; a file is read once; a cycle is an error.
- The files hold only term-layer declarations: `nbg_surface_compiler.ML` does not read them, and the
  layer does not read class-layer declarations.
- A theorem's number (`id` of `TheoremRecord`) is its position in the library, counted from 1.
