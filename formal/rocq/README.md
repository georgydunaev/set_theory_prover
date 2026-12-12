# Rocq sketch of typetheory.ML

`TypeTheory.v` models the structure of `program/types/typetheory.ML` as one inductive family
`Tm : Sort -> Type`. The sort is an index, `SExpr` is the metalevel step (SML `expre`), and the
level-polymorphic constructors replace the per-level copies (`Prf` / `Prf_Expre`,
`Large_Obj` / `Large_Term`). There are no pattern functors. It is a development aid, not a goal.
Its twin in Lean is `formal/lean/ObeliskModels/TypeTheory.lean`; change both together.

Build: `coqc TypeTheory.v` (checked with Coq 8.20, Debian package `coq`).
