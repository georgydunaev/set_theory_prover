# Programs that respect every homomorphism

`program/obt/std/abstract.obt` is a small typed programming language with one theorem about all of its programs.
`examples/obt/parity.obt` uses it. Names in `code` are names in these two files. *(On paper)* marks what no program checks.

## The theorem

A program may use an abstract type, `base`, only through constants and binary operations that it is given. Whoever runs the
program chooses what `base` is (`eval`). The language also has functions, which may be arguments of other functions, numbers
with recursion, truth values, pairs and lists.

**`respects`**: let R be a relation between two choices X and Y of `base` that holds between their constants and is kept by their
operations. Then every program gives related results on X and on Y.

Two consequences, for a homomorphism h from X to Y, that is, a function with h(c) = c′ for each constant c and h(x ∘ y) = h(x) ∘′ h(y)
for each operation ∘, where c′ and ∘′ are the corresponding constant and operation of Y:

- `commutes`: h(program(xs)) = program(map h xs), for every program from lists to `base`. One instance is
  h(sum xs) = sum(map h xs).
- `same_number`: program(xs) = program(map h xs), for every program from lists to numbers.

The proof is one induction on programs. For a new program nothing is left to prove.

## What it is good for

- **Compute with less.** `parity.obt` runs one program on numbers and on their parities. `the_lines_agree` says, for every
  program and every input text, that the parity of the first result is the second result. The second run never makes a large number.
  In the same way one can compute modulo any n.
- **Replace an implementation.** If R says "this fast representation stands for that simple one", then after a proof for the
  operations every program may use the fast one.
- **Know what a program cannot see.** `no_test_for_zero`: no program tells the abstract numbers 0 and 2 apart, because a relation
  that is kept by all operations relates them.

## The price

1. The theorem holds for programs written in this language, as terms with numbered variables (`here`, `there`), not for
   every function of a theory file.
2. A program cannot compare abstract values or look into them. It is given only constants and binary operations on `base`,
   and no operation from `base` to truth values.
3. Every program ends, since the only loops are `rec` and `fold`. A search without a bound cannot be written.
4. A program is a term that `eval` runs, so it is slower than the same function written directly.

In DIHoTT (`SIMPLICIAL_TYPE_THEORY.md`) the price is excluded middle for the whole theory. Here it is paid by the programs only:
they cannot decide a question about `base`. The theory around them is unchanged, and excluded middle may be added to it.

## Why it computes and DIHoTT does not

The compiler turns each computation rule into a clause of a program. An axiom has a type and no computation rule, so there is
nothing to run. DIHoTT needs axioms for univalence and for the interval. These two files have none: relatedness (`Rel`) is
defined by recursion on types, and `respects` is proved by induction on programs.

| Draft with directed axioms | Here |
|---|---|
| arrow between two types, by axiom equal to a function | homomorphism: a function with proofs that it keeps constants and operations |
| directed univalence, an axiom | `commutes`, a theorem |
| every function respects arrows, by the rules of an interval | `respects`, a theorem about the programs of the language |
| an axiom that every graph is complete, from which `Empty` follows | not needed |

## Why it is consistent

The type checker does not show that rules are consistent, so this is an argument *(on paper)*. The rules have a model in which
types are ordinary sets and functions are ordinary functions:

- `Ty`, `Ctx`, `Var`, `Prim`, `Tm` and `Env` are the least families of sets closed under their constructors. No constructor takes a
  function from the family that is being defined, so they exist. `var_rec`, `prim_rec` and `tm_rec` are their induction principles.
- `Val`, `RelList`, `Rel` and `RelEnv` are defined by recursion on a type, a list or a context, with one rule for each case.
- `look`, `run_prim` and `eval` are defined by recursion on a variable or a program: each call is on a part.
- `Empty` is the empty set. So no closed term has the type `Empty`.

`type` is not an element of a type, so there is no type of all types and no paradox from one. The model is classical, therefore
excluded middle and the axiom of choice do not contradict these rules. `./obelisk termination` answers `not known` for `eval`, `run_prim`,
`Rel` and `RelEnv`, because they apply functions; for them the third point is the argument. That the compiler translates
correctly is tested, not proved.

## What is known

The theorem is the abstraction theorem of J. Reynolds (*Types, abstraction and parametric polymorphism*, 1983); P. Wadler's
*Theorems for free!* (1989) made its use for programs known. New here is only this form: a language, its theorem and a compiled
program in one theory file.
