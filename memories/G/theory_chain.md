# The repository georgydunaev/theory_chain

The plan is `STEPS.txt` there; its section 6 names the order. Compared with its `main` at e2c6ea7.

## Done
- 2.8 to 2.10 (equality, class terms), 3.1 to 3.3 (functions, inductive definitions, numbers, recursion).
- All four stages are justified in Stage04, without BASE (folder `SetTheory`).
- 4.2, the proof checker: what it accepts is provable in the stage, and it accepts a proof of each theorem of each stage.
- 3.5, the real numbers: an ordered field with least upper bounds, without a new axiom.

## Choices
- Union and infinity (G, 2026-12-29): "these axioms are allowed to have if they are needed to prove something". So an axiom
  comes only together with a theorem that needs it.
- Stage04 has a formula language of its own, and the real numbers came before other work: Claude's picks, not confirmed
  by G.

## Running it
- Install Poly/ML and clone set_theory_prover beside theory_chain; `run.sh` finds it there. `run.sh` loads files of
  `program/base/` by a list, so a new dependency in BASE breaks it.
- `./check.sh kernels` skips tests that passed with the same files; `FRESH=1` runs all.
- A change of `tools.ML` makes all SetTheory tests run again, 8 minutes. The completeness test of Stage04 needs 3 minutes
  and must run alone, because of memory; the workshop folder `class_terms` took 12 minutes and up to 9 GB.
- `run.sh` has a lock. For two runs at once, copy `program/` of the prover and set `SET_THEORY_PROVER` and `CACHE`.

## Proving
- Codes are huge terms: (i = j) has 23,000 nodes, and names for terms are only ML functions. Prove a law for variables
  and put the code in at the end, one class at a time, outermost definition first (`with_class` in `sequents.ML`).
- When something is slow, look for doubling first. Write pairs and relations so that each part occurs once; in `values`
  put the largest term last.
- Split a slow lemma into lemmas about names, and time each alone.
- In proofs by induction the variable must be "n", and no other free variable may have that name. A law used with + as a
  variable s must not bind the name s.
- Save a Poly state after the finished part (`PolyML.SaveState`) and load only the new part. Do not `open` a proof structure
  at top level, which prints for minutes; use `local ... in ... end`.
