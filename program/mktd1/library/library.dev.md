# Notes for the libraries of MKTD1A (`program/mktd1/library/`)

What a library is and how it names those that it uses: `docs/reference/LIBRARIES.md`. `foundations.ML` lists all of them in
an order in which they can be loaded. Which theorem or definition is where: `grep -rl NAME program/mktd1/library program/mktd1/theories`; each
library says in its first comment what it is about.

## Rules for proofs in Standard ML (else `excErr`)

1. **The bound variable of `ComprIff`.** For `b = ClassBound v fm_body` and `eK = CKappa b`, `ComprIff b` proves
   `(v in eK) <-> ((v set) /\ fm_body)` with the same variable `v` on the left as in the binder. For another variable `C`, close it first and
   instantiate: `inst (lo_class ctC) (close_forall_direct v (ComprIff b))`. Never make a second `ClassBound vC ...` and expect
   its `CKappa` to be equal to `eK`: equality is syntactic.
2. **`inst` avoids capture** (`"instance: such substitution is not possible"`). In `inst (lo_class t) th` on `Fora (v1, Fora (v2, ...))`, `t` must not
   contain `v2`, or another inner bound variable whose scope contains `v1`, free. So general lemmas are quantified over variables
   (`vP, vQ, vR`) that do not appear in the terms put in later.
3. **`Ctx_EQuote` is a function, not a constructor.** Do not match on it; pass a `Truth.Expression list` when a context is built, or use `InCtx` and `Weak`.

## The graphs of the stages and of the rank

`def_von_neumann_stage_graph` and `def_set_rank_graph` (`stage_and_rank_graphs.ML`) are comprehensions with a quantifier over classes
inside, not `Inter({graph | laws})`: the latter collects only graphs that are sets and leaves out the global functions. Their certificates
take the variable of the graph and that of the member (`[vV, vz]` and `[vR, vz]`). This is the impredicative comprehension of MK, not a construction of
elementary NBG.

By definition each class function with the laws includes the graph, also when it is a proper class. That such a function exists
is no part of the definition: `stage_functions.mktd1` and `set_rank.mktd1` (`mktd1/theories/`) construct it by transfinite
recursion and state the laws without hypotheses, and `mktd1/theories/closed_classes.mktd1` then removes the premises about stages, rank
and indexed unions from `thm_universe_eq_von_neumann_stage_inter_on`.
