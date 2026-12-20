# nbg_surface_compiler.ML

Reads `.mktd3` files into `NBGCompiler.Type` and `NBGCompiler.Expr`. It is not trusted: a theorem counts
only after `NBGKernelBridge` and the MKTD3 kernel accept its statement and proof.

## Abbreviations

All of them are expanded before any check, so the checkers see only the long form.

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
| `elim_in(h)`, `h : z in { x \| phi }` | `fst(compr(x. phi, z)) h`, a proof of `Set(z) /\ phi(z)` |
| `intro_in(z in { x \| phi }, hSet, hPhi)` | `snd(compr(x. phi, z)) pair(hSet, hPhi)` |
| `use "file.mktd3";` | the definitions and theorems of that file, its path taken from the directory of the using file; it must name the same theory |

## Invariants

- A definition is closed: every variable of its body is bound or a parameter. Expansion therefore
  captures nothing, except through arguments, which `substTermInTerm` substitutes with renaming.
- A formula argument is carried as the class term `{ u | phi }` (`CKappa`), so one substitution
  serves classes and formulas; `reduceType` then replaces the application by `phi` at its argument.
- The names the parser makes up (stored parameters, `noVar`, `elimInName`) contain a space, so no source
  text can write them.
- A bound variable hides a definition of the same name; two definitions never share a name.
- A file begins with `theory NAME;`; there is no default, because the theory decides what its formulas
  and proofs mean. It may name a stronger theory later, never a weaker one: otherwise a theorem could
  cite what its theory does not prove.
- The six theories NBGT, BASE, MKTD1, MKTD2, MKTD3 and ZFCT are told apart by their names
  (`theoryLevelNamed`). All are checked by the MKTD3 kernel; the name restricts what a file may say:
  NBGT and ZFCT have comprehension only for formulas that quantify over sets; a theorem of ZFCT speaks
  only about sets, while its proof may use classes (`checkSetFormula`); a theorem of MKTD2 must pass the
  strict check (`NBGKernelBridge.strictVerdict`). The converse is not claimed: the axioms known here are those of
  NBG with global choice (`initialNBGContext`), and Tarski's axiom is not among them.
- A file uses only files that name the same theory (the same name, not only the same level). Definitions
  wanted in several theories are generated, one file per theory (`tools/generate_common_nbg.py`).
- A used file is read once, also when it is reached by two paths. Its theorems are checked and listed with the others.
- `=` both states equality and starts a proof: the first `=` with a whole formula before it and a whole
  proof after it starts the proof (`parseFormulaAndProof`). `:=` is always the start of the proof.
- `elim_in` and `intro_in` take only classes given as `{ x | ... }` after expansion. For `(A u B)` the
  kernel does not identify membership with the comprehension formula, so `compr` is written there.
- Errors end with the line, and with the file if it is a used one. A syntax error names the line of the
  furthest token reached, every other error the first line of the declaration.

Tests: `tests/test_nbg_definitions.py`.
