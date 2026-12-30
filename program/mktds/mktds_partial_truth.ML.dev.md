# program/mktds/mktds_extension_sets.ML, mktds_extension_term_values.ML

Partial truth definitions for formulas of PA: item 3 of issue #39, plan `docs/want/plans/PLAN_15_PARTIAL_TRUTH.md`. The method, reasoning inside a complete extension h
of PA, and its words (point, reading, atom, numeral): `mktds_complete_extensions.ML.dev.md`.

## Finite sets

- `sets_by env (y, c)`: for each point w there are points p, q that name a finite set (Gödel's β function, `mktds_arithmetic.ML`) with the members x ≤ w for which c holds.
  It is an induction in h on w. `[WHY]` The formula c must not have the variables v0, v1 and w_ free: the formula of the induction binds them.
- `[WHY]` The bound names of the result are p', q' and x', because c often speaks of points named p, q or x.

## The value of a closed term

- `code_evaluates(s, t)`: "the closed term with the number s has the value t". In h it is `evaluatesTo(h, s, t)`.
- A *computation* is a finite set of pairs (s, t), in which each pair comes from other pairs of the set by the rule for 0, S, + or ·. A set is given by the points a, b and a bound c.
- `[WHY]` This is not a rule system like the 50 rules of the proof predicate (`mktds_judgements.ML`). There each premise must have a smaller number than the conclusion. The
  product of a term by 0 has the value 0, and the value of the other factor is larger, so this fails here.
- `[WHY]` "PA proves s = t" can not replace it, because PA does not prove that a provable equation is true.
- `one_more_entry` joins two computations and adds one pair. From it follow `values_by_rules`, one theorem for each rule; `values_of_parts` are the converses.
- `numerals_have_values`: the numeral of n has the value n and no other, for each point n, also one that no numeral of PA names.
