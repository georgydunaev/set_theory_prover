# program/mktds/mktds_partial_truth.ML, mktds_contentual_proofs.ML, mktds_extension_conclusions.ML, mktds_truth_definitions.ML, mktds_extension_sets.ML, mktds_extension_assignments.ML, mktds_extension_term_values.ML, mktds_extension_matching.ML, mktds_extension_sentences.ML, mktds_extension_truth_clauses.ML, mktds_extension_definable_truth.ML

Partial truth definitions for formulas of PA: item 3 of issue #39, plan `docs/want/plans/archive/PLAN_15_PARTIAL_TRUTH.md`. The method, reasoning inside a complete extension h
of PA, and its words (point, reading, atom, numeral): `mktds_complete_extensions.ML.dev.md`.

## Finite sets

- `sets_by env (y, c)`: for each point w there are points p, q that name a finite set (Gödel's β function, `mktds_arithmetic_sets.ML`) with the members x ≤ w for which c holds.
  It is an induction in h on w. `[WHY]` The formula c must not have the variables v0, v1 and w_ free: the formula of the induction binds them.
- `[WHY]` The bound names of the result are p', q' and x', because c often speaks of points named p, q or x.

## Assignments

- An assignment is a number e = ⟨a, ⟨b, c⟩⟩ that names a finite set of pairs (y, v): the variable with the number y has the value v. A variable in no pair has the value 0.
  `[WHY]` 0 and not "no value": then each term has a value at each number e.
- `[WHY]` The truth formula has an assignment, as in the paper, instead of numerals put for the variables. Then "for all y, a" is true at e exactly if a is true at each e' that
  differs from e at y only, and no theorem about substitutions is needed.
- `assignments_have_updates`: for e, y and v there is such an e'.
- `isGivenBy(h, s, e)`: the assignment s of MKTDS, a function from names to points, is the one that the number e names. `updates_match`: it stays so when both are changed at y.

## The value of a term

- `code_evaluates(s, t)`: "the term with the number s has the value t at the assignment t_". In h it is `evaluatesTo(h, e, s, t)`.
- A *computation* is a finite set of pairs (s, t), in which each pair comes from other pairs of the set by the rule for a variable, 0, S, + or ·. A set is given by the points
  a, b and a bound c.
- `[WHY]` This is not a rule system like the rules of the proof predicate (`mktds_judgements.ML`). There each premise must have a smaller number than the conclusion. The
  product of a term by 0 has the value 0, and the value of the other factor is larger, so this fails here.
- `[WHY]` "PA proves s = t" can not replace it, because PA does not prove that a provable equation is true.
- `one_more_entry` joins two computations and adds one pair. From it follow `values_by_rules`, one theorem for each rule; `values_of_parts` are the converses.
- `terms_have_one_value`: a term of PA has at e exactly the value that it has at s, if e gives s. Induction on the term in MKTDS.

## The truth definitions

- `truth_from(t)` is the formula for one more level, where t is asked about the parts. `truth_definition(0)` = `truth_from(⊥)`, `truth_definition(n + 1)` = `truth_from(truth_definition(n))`.
  `[WHY]` It begins with `truth_from(⊥)` and not with the case of equations alone: then each theorem about `truth_from` is about all of them. There is no case for ⊥, so ⊥ is not true.
- The level of a formula is a bound for its depth. Equations and ⊥ have each level.
- The only free variable is n_, the pair of the number of a formula and an assignment. `isUniformIn(h, t)`: the values of other variables do not matter to t.
- `truth_is_defined`: in h, `truth_definition(n)` says of each formula of level n and each e whether the formula holds at the assignment that e gives. Induction on n in
  MKTDS, by Tarski's conditions (`mktds_extension_truth_clauses.ML`).
- `truth_definition_is_correct`: this for sentences, as a theorem of PA, by completeness. `[WHY]` Sentences only, at the assignment without entries, `no_assignment`. The value
  of the free variables of a formula would have to be collected in an assignment by another formula.
  The truth formulas `sigma_truth(n)` for the levels Σₙ do this, for formulas with free variables: `mktds_formula_levels.ML.dev.md`.

## The proof of consistency for a given proof

Section 3 of the paper, for a proof u of a sentence c of level n (`mktds_contentual_proofs.ML`):

- `what_a_proof_proves_is_true`: PA proves "each formula that u proves is true, by `truth_definition(n)`". It needs that u proves c only: `proof_has_one_conclusion`, which holds
  in h for each number as a proof, by induction along the rules.
- `truth_excludes_falsity`: from this and `falsity_is_never_true` PA proves that u is no proof of ⊥. Only this step says ⊥.
- `[WHY]` The formula that u proves, and not all formulas in u, as in the paper with its conjunction E. A formula inside u is what a part of u proves, and the part is a proof too. So the
  conjunction adds nothing here, where "consistent" says that no proof has ⊥ as its last formula.
- `[WHY]` Not a new fact: PA decides "u is a proof of ⊥" for each tree u without any truth definition (`consistency_instances_provable`). New is the reason.

## Traps

- `code_updates`, `code_assigns` and `code_among` bind v4, v5, u_, a_, b_ and c_. Use other variables around them. The bound variable of a formula must not be w_ or t_ either.
- `body_of` gives new bound names at each call: call it once and keep the result.
- `opened_fresh` and `folded` only know binders over a class ("for all x in A"). For other binders use `close_def_with`.
