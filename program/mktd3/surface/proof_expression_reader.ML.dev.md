# proof_expression_reader.ML

Reads `.mktd3` files into `ProofExpressions.Type` and `ProofExpressions.Expr`. It is not trusted: a theorem counts
only after `ProofExpressionToPedestal` and the MKTD3 pedestal accept its statement and proof.

## Abbreviations

All of them are expanded before any check, so the type checkers see only the long form.

| Written | Means |
|---|---|
| `formula F = phi;` | `F` stands for the formula |
| `class C = { x \| phi };` | `C` stands for the class (any class term) |
| `class Inter(A, B) = ...;` | a definition with class parameters, used as `Inter(X, Y)` |
| `formula Not(P : Formula) = P -> Bot;` | a formula parameter, used as `Not(x in A)` |
| `formula AtMostOne(P(x) : Formula) = ...;` | a parameter that depends on a class, used as `AtMostOne(u. u in A)` or with the name of a formula of one class |
| `theorem t (A B : Class) (h : phi) : psi = p;` | `forall`/`->` in the statement, `Lam`/`fn` in the proof |
| `forall (A B : Class) (x : Set). phi`, `Lam (A B : Class) => p`, `fn (h : phi) (k : psi) => p` | one binder per name |
| `h[a, b]` | `tapp(tapp(h, a), b)` |
| `let val h : phi = p val k : psi = q in r end` | `(fn (h : phi) => (fn (k : psi) => r) q) p` |
| `elim_in(h)`, `h : z in { x \| phi }` | `fst(compr(x. phi, z)) h`, a proof of `isSet(z) /\ phi(z)` |
| `intro_in(z in { x \| phi }, hSet, hPhi)` | `snd(compr(x. phi, z)) pair(hSet, hPhi)` |
| `library theorem NAME : phi;` | later proofs may cite the MKTD3 library's theorem NAME, stated as phi; its proof is not read here |
| `use "file.mktd3";` | the definitions and theorems of that file, its path taken from the directory of the using file; it must name the same theory |

## Signs

`∈ ⊆ ∧ ∨ ¬ ∀ ∃ → ↔ ⊥ ⊤ ∪ ∩ ∅ ω` are read as the words of the language; the table `signs` in the file is the whole list.
They change nothing after the lexer, and only this language has them (Morty, 2026-12-30, user experience, proposal 8).

## Invariants

- A definition is closed: every variable of its body is bound or a parameter. Expansion therefore
  captures nothing, except through arguments, which `substTermInTerm` substitutes with renaming.
- A formula argument is carried as the class term `{ u | phi }` (`CKappa`), so one substitution
  serves classes and formulas; `reduceType` then replaces the application by `phi` at its argument.
- The names the parser makes up (stored parameters, `noVar`, `elimInName`) contain a space, so no source
  text can write them.
- A bound variable hides a definition of the same name; two definitions never share a name.
- A file begins with `theory MKTD3;` and names its theory once: a `.mktd3` file is of the theory
  MKTD3 (decision `mktd3/one-theory`), since only the MKTD3 pedestal checks its proofs. Another name,
  or a second `theory` line, is refused (`theoryLevelNamed`). The levels of `ProofExpressions.TheoryLevel`
  below MKTD3 remain for the proofs in SML (`program/mktd3/surface/`) and `program/mktd3/library/nbg_quat_*.ML`; no `.mktd3` file names them.
- A used file is read once, also when it is reached by two paths. Its theorems are checked and listed with the others.
- `=` both states equality and starts a proof: the first `=` with a whole formula before it and a whole
  proof after it starts the proof (`parseFormulaAndProof`). `:=` is always the start of the proof.
- The reader believes the statement of a `library theorem`. The translator puts the library's theorem in its place, and the
  pedestal refuses a proof that cites it with another statement (`tests/test_nbg_theory_files.py`).
- `(eps x. phi)`, `choice(x. phi)`, `limitation_of_size(A)`, `Injective(F, A, B)`, `isTransClass(A)` and `isOrdClass(A)` are the
  signs of `ProofExpressions` for global choice, its axiom, the axiom of limitation of size and three predicates.
- `elim_in`, `intro_in` and `compr` take only classes given as `{ x | ... }` after expansion. `(A u B)`,
  `(A n B)`, `{a}`, `{a, b}`, `U(A)`, `Inter(A)` and `P(A)` are defined by their members, so
  `unfold(h, (z in A) \/ (z in B))` and `fold` lead from and to a membership in them.
- Errors end with the line, and with the file if it is a used one. A syntax error names the line of the
  furthest token reached, every other error the first line of the declaration.
  `tools/error_messages.py` explains them for `./obelisk check`; it recognises them by their words.

Tests: `tests/test_nbg_definitions.py`, `tests/test_nbg_theory_files.py`.
