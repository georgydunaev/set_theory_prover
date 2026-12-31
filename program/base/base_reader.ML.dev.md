# program/base/base_reader.ML: theories of BASE as text

`theories/*.base` hold the definitions and theorems of BASE as text: `basic.base`, `pairs.base`, `sets.base`,
`relations.base`, each using the one before it. The reader builds each proof with `BaseTrees` and with the two proof
searches, so every theorem is a value of `BasePedestal.thm`. It is not trusted: a wrong reader can refuse a proof, or prove another
formula than the text says, but no formula that is not derivable.

Grammar: `docs/reference/syntaxes/grammars/base.peg`. [WHY] The language is BASE's own; NBGT has another one
(`../nbgt/nbgt_reader.ML.dev.md`), because each system has its own proof language (operator, 2026-12-30).

## Terms and formulas

| Text | Meaning |
|---|---|
| `0`, `V`, `omega` | the empty class, the class of all sets, the natural numbers |
| `{x \| p}` | the class of the sets x with p; `{a, b}` and `{a}` are unordered pairs, `<a, b>` is the Kuratowski pair |
| `f[a]` | the image of a under f |
| `union(a)`, `power(a)`, `successor(a)`, `choice(a)`, `f(a, b)` | the terms of these names, and those defined by `define` |
| `a in b`, `a = b`, `a c= b` | membership, equality, subclass |
| `~`, `/\`, `\/`, `-->`, `<-->` | from the strongest to the weakest; `/\`, `\/` and `-->` are bracketed to the right |
| `forall x y. p`, `exists x. p` | over all classes; the formula reaches as far as possible |
| `forall x y : set. p`, `exists x : set. p` | over sets: `isSet(x) --> p`, `isSet(x) /\ p` |
| `forall x in a. p`, `exists x in a. p` | over members: `x in a --> p`, `x in a /\ p` |
| `P`, `Q`, `R`, `F(t)` | the metavariables of the axioms: a statement with one holds for every formula in its place |

## Declarations

| Text | Meaning |
|---|---|
| `use "f.base";` | reads that file first, if it was not read yet; the name is relative to the folder of this file |
| `axiom a : p;` | the axiom a of the pedestal; refused if the pedestal states another formula |
| `define f(x) := t;`, `predicate P(x) := p;` | abbreviations |
| `theorem c : p ...;`, `lemma c : p ...;` | a theorem; a lemma is a step on the way and is not listed |

The proof of a theorem is `by search`, `by search(l1, l2)` or `by search(l1; unfolding P)`: `ClassProver` finds it from the named theorems
and may unfold these predicates. Or it is `by REASON`, or `proof ... qed`.

## Lines and reasons

A line changes what is left to prove. `h : p and k : q` names the parts of the conjunction `p /\ q`; it may stand after `assume`,
`have` and `with`.

| Line | Meaning |
|---|---|
| `fix x y;` | for `forall x y. p` |
| `assume h : p;` | for `p --> q`; q is left |
| `let f := t;` | f abbreviates the term t in the rest of the proof |
| `have h : p by REASON;`, `have h : p proof ... qed;` | a step |
| `obtain x with h : p from REASON;` | the reason proves `exists x. p` |
| `show REASON; qed` | ends the proof |

| Reason | Proves |
|---|---|
| `h` | the hypothesis, step, theorem or axiom h |
| `h[a, b]` | `forall x y. p` at the terms a and b |
| `h k` | q, from `p --> q` and p |
| `(h, k, l)`, `fst(h)`, `snd(h)` | a conjunction from its parts, and the parts |
| `fn(h. k)` | `p --> q`, where k proves q from h : p |
| `witness(t, h)` | `exists x. p`, where h proves p at t |
| `refl(t)`, `subst(x. p, e, h)` | `t = t`; p at b, from e : `a = b` and h : p at a |
| `comprehension(t, {x \| p})` | `t in {x \| p} <--> isSet(t) /\ p` at t |
| `tableau(h, k)`, `tableau(h; keeping f)` | what `BaseTableau.by` finds from the reasons; the abbreviations after `keeping` are not unfolded |

`(h, k)`, `fn`, `witness` and `tableau` stand only where the formula to prove is known: after `show`, `by` and `from`, and as a premise.
A name that is taken is refused. A refusal names the file and the line on which the refused declaration or line of a proof begins.

Test: `tests/test_base_reader.py`. It also compares the statements with those of the SML files of the same theorems.
