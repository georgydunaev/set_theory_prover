# program/mktds/: MKTDS, class theory with schemes

What the system is: `FACTBOOK.md` section 1. Decisions: `docs/decided/decisions.txt`, part `mktds`.

## Files

| File | Content | Trusted |
|---|---|---|
| `mktds_pedestal.ML` | language, side conditions, definitions, axioms, rules, the use of theorem schemes, the formula of a side condition | yes, all of it; it loads nothing |
| `mktds_print.ML` | formulas and side conditions as text | no, but a wrong display would mislead a reader |
| `mktds_deduction.ML` | derived rules; `unfold`, `fold`: definitions; `reduction`: connectives and quantifiers by ⊥, ⟶ and ∀; `convert`: two formulas that differ in definitions and names of bound variables imply each other | no |
| `mktds_base_recorder.ML`, `mktds_from_base.ML` | record the proofs of BASE, and prove their statements again here, step by step | no |
| `mktds_side_conditions.ML` | proves metalemmas | no |
| `mktds_prover.ML` | propositional logic, instances, opening of definitions | no |
| `mktds_proof_codes.ML`, `mktds_selector_proofs.ML`, `mktds_truth_classes.ML` | coded theories, selector proofs, examples (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_theorems.ML` | theorem schemes, and theorems that use them | no |
| `site/` | the pages | no |

Test: `python3 tests/test_mktds_pedestal.py`.

## What a theorem of the pedestal says

A value of `thm` has conditions C, hypotheses H and a conclusion p. Put a variable, term or formula for each metavariable. The
pedestal's invariant is: if every condition in C holds for the result, p follows from H by the rules, the axioms and the definitions.
Without metavariables and with C empty this is an ordinary theorem (`is_theorem`).

- `[WHY]` One shape for all syntax. `Node (symbol, variables, arguments)` binds each of its variables in each argument. So free
  variables, substitution and the side conditions have one clause for all symbols, defined ones included, and the codes have one constructor for binding.
- `[WHY]` Substitution is literal: it does not rename. That nothing is captured is the condition `FreeFor`, and each rule that
  substitutes demands it. In a scheme, `Sub` stays until the conditions known decide it (`with_conditions`).
- `[WHY]` `rest` replaces a condition only by equivalent ones, and refuses a condition without metavariables that is false.
- `[WHY]` `instantiate` decides nothing. An open condition is removed only by `discharge`, with a theorem without hypotheses,
  metavariables and open conditions.
- `[WHY]` The connectives and quantifiers are primitive symbols with rules, not abbreviations: a scheme of definitions is not needed.
  Each rule holds if the symbol is read as its usual abbreviation by ⊥, ⟶ and ∀, so the rules add no strength (an argument on
  paper). They are enough: `MKTDSDeduction.reduction` proves each symbol equivalent to that reading.
- `[WHY]` And and Or take a finite list of formulas (decision mktds/list-connectives). `orE` gets its conclusion as an argument, because the
  empty disjunction has no case that shows it. The code of a node applies the code of its symbol to one argument after the other, so
  lists of different lengths have different codes.
- `[WHY]` A constant, a function symbol or a predicate symbol is defined by one sentence, a theorem without metavariables and side
  conditions (`definition`); `allE` gives its instances. Its arguments are the only free variables of the body, so it can be eliminated.
- `[WHY]` The bound variables of a defining sentence may be named freely. Otherwise a proof would first rename them, which is a
  long proof, whenever a term contains one of the names.
- `[WHY]` `Node` binds in every argument, also in the class a of `AllIn` and `ExIn`. So their rules demand that x is not free in a.

## The formula of a side condition

`statement` maps a condition without metavariables to a formula. A name is the list of the bits of its characters, made of pairs
over the empty class. A code is a variable, a constant, an application or a binder. `NotFreeIn (x, c)` says that c is in every class
that is closed under the ways to build a code without x free; `FreeForIn (t, x, c)` likewise.

- `[WHY]` Least classes and not recursion: a proof follows the expression and uses one closure property at each node, and no theorem of recursion is needed.
- Discharging is safe if the theory is consistent (an argument on paper, not formalised). Let a condition `NotFree (x, e)` be
  false. Only finitely many codes of parts of e have x free. The class of all sets except these is closed, because pairs of sets
  are injective and the names are different, so the theory proves that the code of e is not in it. So it refutes `NotFreeIn`.
  `FreeForIn` and `Distinct` likewise. A consistent theory proves no false side condition.
- The use of a theorem scheme adds no strength: the proof of the scheme, with the instance put in, is a proof by the rules alone.

## Not done

- Metalemmas with metavariables. A scheme that uses a scheme keeps the side conditions of the instance as its own.
- Metalemmas for all conditions of a theorem scheme at once.
- A source format, and papers on the syntax, the rules and a model.
