# program/mktds/mktds_explicit_proofs.ML, mktds_complete_induction.ML, mktds_shared_programs.ML, mktds_induction_selector.ML, mktds_inner_proofs.ML, mktds_inner_induction.ML

Example 1 of Artemov's article: complete induction for each formula, its selector, and the check of the selector inside PA. Words (point, reading, numeral):
`mktds_complete_extensions.ML.dev.md`.

- An instance is a triple ⟨y, ⟨p, e⟩⟩. `[WHY]` The formula has a second variable y, and p with y for x. To compute them from p is a program for substitution, which says nothing
  about induction. `each_formula_has_instance` shows that no formula is left out.
- `[WHY]` y is not d_, the variable that "at most" binds: else y < t would say something else. y may be b_, the bound variable of the two theorems about <: then it is bound there.
- A proof is a term of `by_axiom` and `by_mp`, also below "for all x, for all y": each axiom with quantifiers in front is an axiom again, and `distributed_twice` does modus
  ponens there. `[WHY]` No rule of generalization is needed, and the term is built from p, y and e by pairs only, so it is primitive recursive and a term of PA.
- The two theorems about < are parameters u and w, proofs of any kind. `[WHY]` They do not depend on p; to write them out would make the term longer and show nothing.
- `check` of `mktds_explicit_proofs.ML` proves in MKTDS that a term is a proof; `inner_check` of `mktds_inner_proofs.ML` does the same in a complete extension h, where y, p, e
  are any points. So the same term is checked twice, and by completeness PA proves the second result for all numbers.
- Facts of h that the check in MKTDS has from side conditions are theorems by induction along the rules: `names_are_trees`, `same_or_different`, `variable_for_itself`,
  `replaced_is_absent`.
- `[WHY]` The conditions in PA say "y is not the number of x" as an inequality of numbers, as in MKTDS, and not with the judgement says_different. `same_or_different` gives this.
- `[WHY]` The term of PA is written out in the theorem and has no symbol of its own: with a symbol of five arguments the reading of `code_is_proof_of` failed, and the cause was not looked for.
- `mktds_shared_programs.ML`: `[WHY]` run_for (`mktds_program_steps.ML`) writes the whole program in each step, which is too slow for this term. Here a program is only
  known to exist for each part, and equal parts are used once.
