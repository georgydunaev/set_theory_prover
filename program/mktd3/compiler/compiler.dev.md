# The compiler from ODL to Standard ML and CakeML

`./obelisk compile FILE.odl [NAME] [--target sml|cakeml] [-o OUT]` prints the program for NAME and
everything it needs, or for the whole module. `-o OUT.sml` and `-o OUT.cml` write a source file;
any other OUT is built with `polyc` into a program that reads the `Nat` parameters of NAME from the
command line and prints the result. `./obelisk check FILE.odl` only checks.

## Passes

| File | Pass |
|---|---|
| `../odl/odl_module.ML` | parses the module; `DependentTypeChecker` checks every definition; `definitions` hands over the checked types and bodies |
| `compiler_erasure.ML` | removes types, propositions and proofs; the rest becomes the intermediate language |
| `compiler_lifting.ML` | `lift`: every recursor becomes a recursive function; `reachable`: dead code goes; `lower`: case distinction on numbers becomes a test for zero; `rename`: every binder gets a name that shadows nothing |
| `compiler_printer.ML` | prints Standard ML or CakeML, and optionally `main` |
| `compiler_driver.ML` | `OdlCompiler.compile` runs the passes |
| `compiler_ir.ML` | the intermediate language: simply typed, with polymorphic global definitions |

`CompilerIR.checkProgram` type-checks the intermediate program after every pass.

## What is translated

- `Nat` becomes unbounded integers (`IntInf.int`, in CakeML `int`); `A * B`, `List`, `Sum` and
  `Tree` become tuples, lists and the datatypes `either` and `tree`.
- `nat_rec`, `list_rec`, `tree_rec` become recursive functions, `sum_rec` a case distinction. If
  the branches are functions, their parameters become parameters of the recursive function. A
  recursive call whose result the step does not use is not generated.
- Type parameters `Pi (R : LargeType i)` of a definition become ML type variables.
- Proofs disappear: parameters whose type is a proposition (an inhabitant of `Prop` or an `Id`),
  and proof components of a `Sigma`. `Sigma (v : Nat) * Id Nat v (add n m)` becomes `nat`.
  A proof as payload of `Sum`, `List` or `Tree` becomes `()`, because the constructor is data.

## What is rejected

With an error that names the definition and the reason, and without any output:

- a polymorphic function used as a value or parameter (higher rank), so also Church encodings such
  as `Pi (R : LargeType 0) -> ...` as the type of data. [WHY] ML type parameters exist only on
  definitions. `./obelisk extract` still handles a `Nat` result of such a module by normalisation;
- a polymorphic definition used without its type arguments;
- a type parameter replaced by a proposition or a universe;
- types computed from values, type families as data, pairs with a type as component, and a recursor
  whose result has a different ML type for different values;
- `Set`, `Class`, W-types and constants without a definition.

Without NAME, one rejected definition rejects the module. With NAME, only what NAME uses counts.

## What is known about correctness

**Nothing is proved about the translation.** No theorem says that the generated program computes
the value of the ODL term. The compiler, the ML compiler and its run-time system are trusted. The
evidence is: the input is accepted by the pedestal; the intermediate program is typed after every
pass; and the examples listed in `docs/reference/bootstrap/BOOTSTRAP.md` gave the same results as the ODL
evaluator. The argument for erasure is that a proof never determines a value: a recursor on data
takes data, and the pedestal admits `transport` only into propositions, so its result is a proof.

The generated functions expect arguments that are not negative: ML's integers have more values
than `Nat`. `main` checks its input; a caller of the source file has to do this. Recursion on a
number n makes n calls, so large inputs need stack space. `tests/test_odl_compiler.py` compares
both outputs for the example modules with the ODL evaluator; the CakeML part needs the CakeML compiler
(`CAKEML_DIR`, by default the one in `/botworkspace/installed/cakeml/`) and is skipped without it.
