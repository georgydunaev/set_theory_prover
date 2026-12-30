# Programs that run for ever and never get stuck

`program/obt/std/later.obt` gives recursion for endless data: streams and servers. `examples/obt/totals.obt` uses it. Names in `code` are names in
these two files.

## The idea

The definition xs = cons(1, xs), where cons(1, xs) is 1 followed by xs, is good: each step gives an element. The definition
xs = rest(xs), where rest(xs) is xs without its first element, is bad: it never gives one. The type `(Later A)` tells them apart. It is "an A, one step from now". A recursive definition may use itself only later.

To make this precise, a type is a family `(A n)`: what is known after n steps. A stream after n steps is its first n + 1 elements. Such families, with
maps that forget the last step, are the presheaves on the natural numbers.

| Theorem | Meaning |
|---|---|
| `fix_unfolds` | every function f from `Later A` to `A` has a fixed point: `fix f` = f(`next`(`fix f`)), where `next` takes what is known now to what is known later |
| `fix_unique` | f has only one fixed point, so two programs that satisfy the same equation are equal at every step |
| `fix_natural` | what is known after n steps stays true after n + 1 steps, if f respects this |
| `serve_causal` | the first answers of a server do not depend on later requests |
| `serve_answers` | the server gives the same answers as a simple function on lists |

In other systems these laws are axioms or special rules. Here `fix` is ordinary recursion on the step, so there is no axiom, and it compiles.

## The example

`totals.obt` answers each number at once with the sum so far.

```sh
./obelisk run examples/obt/totals.obt
```

`answers_right` is `serve_answers` for this program, and `answers_in_time` is `serve_causal`. The program that runs is the function on lists
(`answers`), which reads its input as it is typed; `answers_right` says that it gives the answers of the server.

## Limits

- The step n is visible in every type and term. A theory with `Later` as a type former would hide it.
- `answers_in_time` is about values: no answer depends on a later request. That the compiled program also prints an answer before it reads the
  next request is tested (`tests/test_obt_run.py`), not proved.
- A recursive definition has to be written with `fix`, or by recursion on the step.

The idea is due to H. Nakano (2000); its model in presheaves on the natural numbers is from L. Birkedal, R. Møgelberg, J. Schwinghammer and
K. Støvring, *First steps in synthetic guarded domain theory* (2012).
