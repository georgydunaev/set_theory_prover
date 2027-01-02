# program/mktds/: MKTDS, class theory with schemes

What the system is: `FACTBOOK.md` section 1. Decisions: `docs/decided/decisions.txt`, part `mktds`.

## Files

| File | Content | Trusted |
|---|---|---|
| `mktds_pedestal.ML` | language, side conditions, definitions, axioms, rules, the use of theorem schemes, the formula of a side condition | yes, all of it; it loads nothing |
| `mktds_print.ML` | formulas and side conditions as text | no, but a wrong display would mislead a reader |
| `mktds_deduction.ML` | derived rules; `unfold`, `fold`: definitions; `reduction`: connectives and quantifiers by ⊥, ⟶ and ∀; `convert`: two formulas that differ in definitions and names of bound variables imply each other | no |
| `mktds_reasons.ML` | the reason `by` of `.mktds` files: a step from the facts named | no |
| `mktds_coded_reasons.ML` | the reason `derived by` of `.mktds` files: a step inside a coded theory | no |
| `mktds_schemes.ML` | a scheme that uses a scheme, with the side conditions derived | no |
| `mktds_base_recorder.ML`, `mktds_from_base.ML` | record the proofs of BASE, and prove their statements again here, step by step | no |
| `mktds_set_facts.ML` | sets, pairs and the empty class, for the side conditions (`mktds_side_conditions.ML`) | no |
| `mktds_side_conditions.ML` | proves metalemmas, also one for several conditions and for conditions with metavariables | no |
| `mktds_prover.ML` | propositional logic, instances, opening of definitions | no |
| `mktds_proof_codes.ML`, `mktds_selector_proofs.ML`, `mktds_truth_classes.ML` | coded theories, selector proofs, examples (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_selector_instances.mktds`, `mktds_provability_logic.mktds` | what a selector proof gives; the theorems of Löb and Gödel from the derivability conditions | no |
| `mktds_proof_steps.ML` | proof steps and terms that many of the files below use, in groups (nested structures); a step that a second file needs is moved here, not copied | no |
| `mktds_set_induction.ML` | from u in {x \| p} to p[u/x] and back, and induction on the elements of sets | no |
| `mktds_explicit_selectors.ML`, `mktds_explicit_consistency.mktds` | the consistency results with explicit selectors (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_arithmetic.ML` | Peano arithmetic as a coded theory (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_arithmetic_equations.ML` | PA decides each equation between closed terms (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_arithmetic_bounds.ML` | PA decides a formula with a bounded quantifier (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_arithmetic_laws.ML` | PA proves the laws of + and * for closed terms (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_arithmetic_divisibility.ML` | "divides" and "is invertible" about closed terms, for the names of finite sets (`mktds_arithmetic_sets.ML`) | no |
| `mktds_arithmetic_sets.ML` | two numbers name a finite set of numerals (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_named_sets.ML` | each finite set of numerals is named by two numbers (`mktds_arithmetic_sets.ML`) | no |
| `mktds_arithmetic_numbers.ML` | the numbers of coded formulas and proofs (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_substitution_values.ML` | a substitution in a code has one result (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_tree_programs.ML` | primitive recursive functions on trees, and a primitive recursive selector (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_arithmetic_model.ML` | PA is consistent, by its standard model (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_arithmetic_search.ML` | PA decides "the least number with r has q" (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_proof_rules.ML` | how names, terms, substitutions and proofs are built, read backwards (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_arithmetic_values.ML` | numerals put for the variables of a code, by an environment (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_arithmetic_truth.ML` | truth of a formula in an environment, as provability in PA (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_arithmetic_formulas.ML` | what a given formula with bounded quantifiers says (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_tree_order.ML` | the number of a part of a tree is smaller (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_added_axioms.ML` | a coded theory with a class of axioms, and the deduction theorem for it (`mktds_set_theory.ML.dev.md`) | no |
| `mktds_set_theory.ML` | ZF with the numbers of PA as a coded theory (`mktds_set_theory.ML.dev.md`) | no |
| `mktds_judgements.ML` | 89 rules for judgements: 50 about names, terms and proofs of PA, 19 about runs of programs and the axioms that they list, 20 about proofs in ZF with numbers (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_judgement_rules.ML` | each true judgement comes from smaller ones by a rule (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_tree_proofs.ML` | a tree that PA proves has a proof that is a tree (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_tree_codes.ML` | terms of PA for the numbers of trees (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_rule_formulas.ML` | a formula of PA for each rule (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_true_numbers.ML` | one formula says 'n is the number of a true judgement' (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_proof_formula.ML` | the formula "x is the number of a proof and of its last formula" (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_proof_predicate.ML` | PA proves or refutes each instance of it, as it should (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_diagonal_predicate.ML` | PA decides which numbers are diagonal pairs of a given formula (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_diagonal_lemma.ML` | formulas of PA have fixed points (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_provability.ML` | the provability formula of PA, and the first derivability condition (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_fresh_names.ML` | names that a code does not use (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_complete_extensions.ML` | what is in each complete extension of PA is a theorem of PA (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_values.ML` | codes with values put for their variables (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_points.ML` | the numbers of a complete extension form a model of PA (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_truth.ML` | what a formula of PA says about these numbers (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_arithmetic.ML` | arithmetic and induction for these numbers (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_steps.ML` | what 'a rule leads to n' says there (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_certificates.ML` | certificates there: they exist for each number and agree (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_truths.ML` | the true numbers there, and the rules that lead to them (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_order.ML` | the number of a part is smaller, there (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_rules.ML` | the 89 rules lead from true numbers to true numbers (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_inversion.ML` | induction along the rules (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_proofs.ML` | true statements about trees, substitutions and proofs (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_quotations.ML` | each number of a tree has one quotation there (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_trees.ML` | the numbers of true statements about given trees are true there (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_provability.ML` | what the provability formula says there, and the second derivability condition (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_substitution.ML` | substitutions and quotations of given terms, there (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_reflection.ML` | PA proves each rule, as a formula (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_rules_provable.ML` | the rules lead from reflected numbers to reflected numbers (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_true_numbers.ML` | each true number is reflected (`mktds_extension_conditions.ML`) | no |
| `mktds_extension_conditions.ML` | each true number is reflected, and the third derivability condition (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_numerals.ML` | numerals for all numbers there, also those that no numeral of PA names (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_numeral_sums.ML` | each number there has one numeral, and PA proves sums, products and differences of numerals (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_named.ML` | closed terms there as names of numbers (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_tuples.ML` | PA decides for each numeral if it is the number of a tuple (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_smaller.ML` | the logic of PA inside a complete extension, and the true numbers below n (`mktds_extension_refutation.ML`) | no |
| `mktds_extension_refutation.ML` | PA refutes each step of a rule to a number that is not true (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_refuted_steps.ML` | PA refutes each step to a number that is not true, one theorem for each rule (`mktds_extension_refutation.ML`) | no |
| `mktds_extension_search.ML` | PA refutes each number that is not true, at its numeral (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_instances.ML` | PA proves true numbers and refutes others at each name, and generalises there (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_open_formulas.ML` | the formula 'a is provable at the numeral of n', for a formula a with the free variable n (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_extension_sets.ML` | a formula describes a finite set there, up to any bound (`mktds_partial_truth.ML.dev.md`) | no |
| `mktds_extension_assignments.ML` | a number there gives values to variables (`mktds_partial_truth.ML.dev.md`) | no |
| `mktds_extension_term_values.ML` | the value of a term at a coded assignment, as a formula of PA (`mktds_partial_truth.ML.dev.md`) | no |
| `mktds_extension_matching.ML` | coded and given assignments, and the terms that have the same value at both (`mktds_partial_truth.ML.dev.md`) | no |
| `mktds_extension_sentences.ML` | sentences mean the same there at each assignment (`mktds_partial_truth.ML.dev.md`) | no |
| `mktds_iteration.ML` | A(0) = a and A(n + 1) = f(A(n)), for an operation f on classes (`mktds_added_axiom.ML.dev.md`) | no |
| `mktds_truth_definitions.ML` | the formula 'the formula of level n with the number f is true at the assignment e' (`mktds_partial_truth.ML.dev.md`) | no |
| `mktds_extension_truth_clauses.ML` | Tarski's conditions for the truth definitions, there (`mktds_partial_truth.ML.dev.md`) | no |
| `mktds_extension_definable_truth.ML` | the truth definition n is the truth of the formulas of level n, there (`mktds_partial_truth.ML.dev.md`) | no |
| `mktds_partial_truth.ML` | PA proves that truth definition n is right for the sentences of level n (`mktds_partial_truth.ML.dev.md`) | no |
| `mktds_extension_conclusions.ML` | a number there is a proof of one formula at most (`mktds_partial_truth.ML.dev.md`) | no |
| `mktds_contentual_proofs.ML` | PA proves that what a given proof proves is true, so it is not falsity (`mktds_partial_truth.ML.dev.md`) | no |
| `mktds_inner_examples.ML` | PA proves for all trees x at once that an explicit term is a proof of 'x implies not not x' (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_inner_schemes.ML` | a strong proof gives a selector that PA verifies, a primitive recursive function (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_invariant_statements.ML` | the four formulas by which PA verifies the selector for all proofs, for a formula letter (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_invariant_assignments.ML` | assignments there that give one value to each name, and their updates (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_invariant_terms.ML` | term points there have one value; absent variables and substitution in terms (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_invariant_steps.ML` | PA proves that the invariant starts, goes up and is kept (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_invariant_shapes.ML` | true judgements about absence and substitution there, taken apart by the shape of the formula (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_invariant_values.ML` | values there of numbers that need not be terms (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_invariant_formulas.ML` | truth there does not depend on absent variables, and agrees with substitution (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_invariant_axioms.ML` | each axiom of PA is true there by a formula that meets Tarski's conditions (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_invariant_conclusions.ML` | PA proves: if t meets Tarski's conditions up to n, n is no proof of falsity (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_letter_templates.ML` | terms with one hole that show how a proof is built around a formula, and their values there (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_letter_substitution.ML` | the template of a formula with its letter replaced, by recursion on codes (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_letter_images.ML` | the image of a formula there, with a formula point put for the letter (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_letter_symbols.ML` | the images of the symbols of PA, one lemma for each (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_letter_absence.ML` | absent variables of images (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_letter_puts.ML` | images agree with substitution (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_letter_proofs.ML` | from a proof in PA with the letter, a template of proofs for each formula put for it (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_letter_statements.ML` | templates of proofs for the four statements of the invariant (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_letter_formulas.ML` | which formulas may be put for the letter (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_letter_inner_formulas.ML` | the same condition said inside PA (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_inner_runs.ML` | runs of programs there: one lemma for each step, and one result at most (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_inner_run_values.ML` | PA proves that each primitive recursive program has exactly one result for each tree (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_inner_programs.ML` | a program for each template and each explicit term about trees, there (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_inner_recursion.ML` | a program that goes along a numeral step by step, there (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_uniform_steps.ML` | the start, the step and the end of the selector's recursion, there (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_uniform_selector.ML` | one primitive recursive selector for the consistency of PA, verified in PA for all x (`mktds_invariant_statements.ML.dev.md`) | no |
| `mktds_two_sequences.ML` | two sequences of classes, each defined from the other (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_formula_levels.ML` | the levels of the formulas of PA: the Sigma_n and the Pi_n formulas (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_quantifier_prefix.ML` | a formula with n quantifiers before it, by turns 'for some' and 'for all', and its level (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_prefix_truth.ML` | what a formula with n quantifiers before it says in a complete extension (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_evaluation_formulas.ML` | the Sigma_1 formula 'the formula with this number has the value 1 at this list of values, after these moves' (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_evaluation_steps.ML` | what the formulas for evaluations say in a complete extension (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_evaluation_joins.ML` | evaluations of a complete extension joined to one, with one more entry (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_evaluation_values.ML` | in a complete extension an entry is in some evaluation exactly if a rule makes it from such entries (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_evaluation_conditions.ML` | for each kind of term and formula: when an evaluation of a complete extension gives it a value (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_values_agreement.ML` | only the values of its free variables matter for a code (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_evaluation_truth.ML` | in a complete extension the evaluations give a bounded formula the value 1 if it is true and 0 if not (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_evaluation_bounded.ML` | in a complete extension each bounded formula has one of the values 1 and 0 (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_evaluation_levels.ML` | in a complete extension a Sigma_n or Pi_n formula is true exactly if its winning moves are a win (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_sigma_truth.ML` | the truth formulas for the levels Sigma_n and Pi_n (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_pi_truth_level.ML` | the truth formula for Pi_n is a Pi_(n+1) formula, for n > 0 (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_variable_lists.ML` | terms of PA that list variables with their names (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_variable_list_values.ML` | in a complete extension the value of a list of variables gives the values of the variables (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_sigma_truth_in_arithmetic.ML` | PA proves Tarski's condition for each Sigma_n and each Pi_n formula, with free variables (`mktds_formula_levels.ML.dev.md`) | no |
| `mktds_explicit_proofs.ML` | proofs in PA that are written out as terms, also below quantifiers, and their check (`mktds_complete_induction.ML.dev.md`) | no |
| `mktds_complete_induction.ML` | PA proves complete induction for each formula, with the proof written out as a term (`mktds_complete_induction.ML.dev.md`) | no |
| `mktds_shared_programs.ML` | one primitive recursive program for a large term (`mktds_complete_induction.ML.dev.md`) | no |
| `mktds_induction_selector.ML` | a primitive recursive selector for complete induction (`mktds_complete_induction.ML.dev.md`) | no |
| `mktds_inner_proofs.ML` | a check of proofs that are written out as terms, in a complete extension (`mktds_complete_induction.ML.dev.md`) | no |
| `mktds_inner_induction.ML` | PA proves for all formulas at once that a term of PA is a proof of complete induction (`mktds_complete_induction.ML.dev.md`) | no |
| `mktds_code_numbers.ML` | a formula of PA for the numbers of codes, and a new variable for each of them (`mktds_complete_induction.ML.dev.md`) | no |
| `mktds_induction_for_codes.ML` | PA proves for each number of a code some instance of complete induction by a term of PA (`mktds_complete_induction.ML.dev.md`) | no |
| `mktds_chain_recursion.ML` | two forms of recursion for programs on trees: on a chain, and on the left part of a sum (`mktds_polynomials.ML.dev.md`) | no |
| `mktds_polynomials.ML` | polynomials as terms of PA, and their Horner form (`mktds_polynomials.ML.dev.md`) | no |
| `mktds_horner_programs.ML` | programs for a number times a polynomial in Horner form, with proofs in PA (`mktds_polynomials.ML.dev.md`) | no |
| `mktds_horner_sums.ML` | a program that adds two polynomials in Horner form, with proofs in PA (`mktds_polynomials.ML.dev.md`) | no |
| `mktds_polynomial_forms.ML` | programs from a polynomial to its Horner form and back, with proofs in PA (`mktds_polynomials.ML.dev.md`) | no |
| `mktds_polynomial_products.ML` | the product of two polynomials is a polynomial, with a primitive recursive selector (`mktds_polynomials.ML.dev.md`) | no |
| `mktds_inner_polynomials.ML` | a formula of PA for the numbers of polynomials, and the four rules that build them (`mktds_inner_polynomials.ML.dev.md`) | no |
| `mktds_inner_polynomial_laws.ML` | inductions over polynomials in a complete extension, and laws of PA at terms with the variable x (`mktds_inner_polynomials.ML.dev.md`) | no |
| `mktds_inner_polynomial_sums.ML` | sums and multiples of polynomials in a complete extension (`mktds_inner_polynomials.ML.dev.md`) | no |
| `mktds_inner_products.ML` | products of polynomials in a complete extension (`mktds_inner_polynomials.ML.dev.md`) | no |
| `mktds_inner_product_selector.ML` | PA proves that products of polynomials are polynomials, and that a selector gives them (`mktds_inner_polynomials.ML.dev.md`) | no |
| `mktds_recognised_polynomials.ML` | a term is a polynomial exactly if PA proves the formula for its number (`mktds_inner_polynomials.ML.dev.md`) | no |
| `mktds_symbol_programs.ML` | trees and programs for terms with many symbols: each symbol is opened once (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_program_statements.ML` | one program for the proofs of Proposition 1: what its parts must do (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_rule_programs.ML` | for each derivation from premises one program that makes a proof in PA from proofs of the premises (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_program_instances.ML` | one program for all instances of a theorem of PA (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_clauses.ML` | programs that prove the values of 0, successors, sums, products and falsity (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_unique_values.ML` | in a complete extension a term or formula has at most one value at a list (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_statements.ML` | the recursion along a formula with its truth proofs: what its parts must do (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_quantifier_rules.ML` | programs for generalisation, instances, and "for all" and "for some" on both sides (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_rules.ML` | programs for the steps of a proof that the truth formula says what a formula says (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_prefix_facts.ML` | PA proves what the first move does in the truth formulas (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_connectives.ML` | programs that prove the values of equations, implications and variables (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_bounded.ML` | programs that prove the values of a bounded "for all" (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_prefix_rules.ML` | programs that put "for all" and "for some" on both sides of an implication (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_prefix_levels.ML` | the first move below the quantifiers of the other moves, for each n (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_prefix_renaming.ML` | the same with other names for the bound variables (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_prefix_instances.ML` | the same for the number of a given formula (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_prefix_moved.ML` | the quantifier of the first move in front (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_prefix_names.ML` | which variables are free in the truth formulas (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_prefix_loops.ML` | programs that go along the quantifiers of the truth formulas (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_prefix_programs.ML` | programs that prove how the truth formulas treat quantifiers, for each n (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_code_recursion_cases.ML` | what a code of a pair, of 0 and of {0} looks like (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_code_recursion_steps.ML` | a recursion on trees that stores its results at the parts (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_code_recursion.ML` | recursion along codes of terms and formulas (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_code_recursion_values.ML` | a program that compares two names, with a proof in PA if they differ (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_code_recursion_beginnings.ML` | a program that sees if a formula begins with a quantifier, with a proof in PA if not (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_code_recursion_expressions.ML` | the formulas of all levels are made of variables, terms, equations, implications and "for all" (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_code_recursion_names.ML` | a program that lists the names of all variables of a formula (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_list_programs_members.ML` | lists of names, their terms, and what they say of the values (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_list_programs_recursion.ML` | recursion along a list of names (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_list_programs_terms.ML` | programs for the term of a list and for "the list gives each variable its value" (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_list_programs_rules.ML` | rules for the values of a list (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_list_programs_changes.ML` | a longer list still gives the names their values, with a proof (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_list_programs_values.ML` | programs that prove which values a list gives (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_steps_tools.ML` | tools for the steps of the recursion along a formula (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_steps.ML` | programs that prove the values of terms, equations and implications, from the proofs for their parts (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_steps_levels.ML` | programs that go from one level of the truth formulas to the next (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_steps_quantifiers.ML` | programs that go from a formula to this formula with a quantifier, at its level (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_steps_bounded.ML` | a program that proves the values of a bounded "for all", from the proof for its formula (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_parts.ML` | parts of bounded formulas and of formulas of the levels Sigma_n and Pi_n (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_parts_codes.ML` | programs that make a code of a term or formula from codes of its parts (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_tables.ML` | tables of truth proofs for the levels 0 to n (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_tables_along.ML` | recursion along a table (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_tables_levels.ML` | programs that make the table for a formula, from the table for its part (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_records.ML` | records of a formula: what the recursion along it keeps (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_shapes.ML` | parts of expressions, and induction for all parts of a tree (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_laws.ML` | the programs that the recursion along a formula uses (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_calls.ML` | the tables for the three kinds of formulas (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_programs.ML` | for each symbol the proof of the value and of the decision (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_tables_of_parts.ML` | for each symbol the table of truth proofs (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_nine_steps.ML` | the nine steps of the recursion along a formula (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_recursion_claim.ML` | the induction: each formula has a right record (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_truth_program.ML` | one primitive recursive function computes the proofs of Proposition 1 from n and the formula (`mktds_truth_program.ML.dev.md`) | no |
| `mktds_extension_derivations.ML` | propositional derivations inside a complete extension of PA (`mktds_set_theory.ML.dev.md`) | no |
| `mktds_proof_notions.ML` | the codes of "t is a proof at the numeral of n" for each notion of a proof, and the notion for PA (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_least_proofs.ML` | if a formula is provable at the numeral of n, exactly one number is its least proof, for each notion of a proof (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_extension_set_proofs.ML` | provability in ZF with numbers, inside a complete extension of PA (`mktds_set_theory.ML.dev.md`) | no |
| `mktds_set_provability.ML` | ZF with numbers proves its own consistency scheme (`mktds_set_theory.ML.dev.md`) | no |
| `mktds_set_consistency.ML` | ZF with numbers does not prove its consistency as one formula, if it is consistent (`mktds_set_theory.ML.dev.md`) | no |
| `mktds_program_runs.ML` | runs of programs as trees, and proofs from the axioms that a program lists (`mktds_program_runs.ML.dev.md`) | no |
| `mktds_extension_listed_proofs.ML` | provability from the axioms that a program lists, inside a complete extension of PA (`mktds_program_runs.ML.dev.md`) | no |
| `mktds_listed_provability.ML` | PA with the axioms that a program lists proves its own consistency scheme (`mktds_program_runs.ML.dev.md`) | no |
| `mktds_listed_consistency.ML` | PA with the axioms that a program lists does not prove its consistency as one formula, if it is consistent (`mktds_program_runs.ML.dev.md`) | no |
| `mktds_listed_proof_notion.ML` | the notion of a proof from PA and the axioms that a program lists (`mktds_program_runs.ML.dev.md`) | no |
| `mktds_listed_selector.ML` | the selector of the consistency scheme of PA with the axioms that a program lists is primitive recursive (`mktds_program_runs.ML.dev.md`) | no |
| `mktds_provability_conditions.ML` | PA's provability operator with fixed points, and the theorems of Loeb and Goedel for PA (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_open_provability.ML` | a provability operator of PA that keeps a free variable (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_consistency_selector.ML` | isProofFormula for PA, its consistency scheme, and a selector for it as a formula (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_program_steps.ML` | primitive recursive programs put together from parts, with choices and recursion on numerals (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_proof_contexts.ML` | programs that build proofs in PA under assumptions (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_decision_programs.ML` | programs that prove or refute formulas of PA, for all inputs of a class (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_numeral_programs.ML` | programs that calculate with numerals and prove what they calculate (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_comparison_programs.ML` | programs that decide equations of terms and compare numerals (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_equation_programs.ML` | equations between terms with values are decided (`mktds_comparison_programs.ML`) | no |
| `mktds_bounded_quantifiers.ML` | the steps in PA for quantifiers up to a term, and inputs with one more value (`mktds_quantifier_programs.ML`) | no |
| `mktds_quantifier_programs.ML` | programs that decide formulas with bounded quantifiers (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_layer_programs.ML` | programs under one more assumption about a variable (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_checked_programs.ML` | a program decides code_checked(t) for a term t with a value (`mktds_layer_programs.ML`) | no |
| `mktds_step_programs.ML` | one program decides 'a rule leads to n from the smaller numbers in the set' (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_truth_sentences.ML` | theorems of PA about the answers for the numbers below n (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_table_contexts.ML` | the context and the inputs of the program that looks into a table (`mktds_truth_tables.ML`) | no |
| `mktds_table_comparisons.ML` | "less than n and in the set" is decided for a number k that is not below n (`mktds_truth_tables.ML`) | no |
| `mktds_table_members.ML` | "less than n and in the set" is decided for a number k below n, by the table (`mktds_truth_tables.ML`) | no |
| `mktds_truth_tables.ML` | one program decides a step from a table of the answers below n (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_truth_programs.ML` | one program proves or refutes in PA, for each n, that n is a true number (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_function_programs.ML` | programs for the values of terms of PA at numerals (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_numeral_sentences.ML` | theorems of PA about numerals, for the search for the least proof (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_sentence_programs.ML` | programs that decide sentences with numerals (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_closed_instances.ML` | theorems of PA with closed terms for their variables (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_quotation_sizes.ML` | a program gives a bound for the size of a quotation (`mktds_recursive_selector.ML`) | no |
| `mktds_least_proof_search.ML` | one program searches for the least proof of "n is no proof of falsity", for each notion of a proof (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_recursive_selector.ML` | the selector of the consistency scheme of PA is primitive recursive (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_number_programs.ML` | the usual primitive recursive functions of numbers, given by programs (`mktds_number_programs.ML.dev.md`) | no |
| `mktds_number_tree_programs.ML` | each primitive recursive function of numbers is computed by a program on trees (`mktds_number_programs.ML.dev.md`) | no |
| `mktds_number_calculus.ML` | primitive recursive functions of numbers put together from parts (`mktds_number_programs.ML.dev.md`) | no |
| `mktds_number_parts.ML` | square roots, and the two parts of the number of a pair, by primitive recursion (`mktds_number_programs.ML.dev.md`) | no |
| `mktds_number_tables.ML` | tables of values as numbers, for recursion on all smaller numbers (`mktds_number_programs.ML.dev.md`) | no |
| `mktds_number_simulation.ML` | each program on trees is a primitive recursive function on the numbers of the trees (`mktds_number_programs.ML.dev.md`) | no |
| `mktds_number_functions.ML` | functions on numerals: primitive recursion on trees and on numbers is the same (`mktds_number_programs.ML.dev.md`) | no |
| `mktds_natural_numerals.ML` | the numerals of PA with 0 and S are a copy of omega (`mktds_number_programs.ML.dev.md`) | no |
| `mktds_added_axiom.ML` | a coded theory with one more axiom, and the deduction theorem (`mktds_added_axiom.ML.dev.md`) | no |
| `mktds_operator_with_axiom.ML`, `mktds_provability_with_axiom.mktds` | provability from one more axiom satisfies the conditions of Löb (`mktds_added_axiom.ML.dev.md`) | no |
| `mktds_arithmetic_extensions.ML` | PA with one more axiom proves its consistency scheme and, if it is consistent, not its consistency (`mktds_added_axiom.ML.dev.md`) | no |
| `mktds_proof_number_pairs.ML` | PA decides its proof predicate at each pair of numerals (`mktds_added_axiom.ML.dev.md`) | no |
| `mktds_true_provability.ML` | if 'a is provable' is true in the standard model, PA proves a (`mktds_added_axiom.ML.dev.md`) | no |
| `mktds_inconsistency_scheme.ML` | PA proves each instance of 'n is no proof that falsity is provable', and not the scheme (`mktds_complete_extensions.ML.dev.md`) | no |
| `mktds_iterated_consistency.ML` | the iterated consistency statements of PA are true (`mktds_added_axiom.ML.dev.md`) | no |
| `mktds_consistency_tower.ML` | the union of PA, PA + Con(PA), ... is consistent (`mktds_added_axiom.ML.dev.md`) | no |
| `mktds_true_number_formula.ML` | PA is right about true numbers: what it proves of a numeral holds (`mktds_decision_programs.ML.dev.md`) | no |
| `mktds_tree_encodings.ML` | codes of trees, and programs that work on them (`mktds_program_runs.ML.dev.md`) | no |
| `mktds_theory_listings.ML` | section 4.1 of the paper for each class of axioms that a program lists (`mktds_program_runs.ML.dev.md`) | no |
| `mktds_tower_program.ML` | a program lists the axioms of the union of PA, PA + Con(PA), ..., which proves its own consistency scheme (`mktds_program_runs.ML.dev.md`) | no |
| `mktds_set_theory_program.ML` | a program lists the axioms of ZF with numbers, and one those of each extension by a program (`mktds_program_runs.ML.dev.md`) | no |
| `mktds_quoted_language.ML` | the code of a formula of MKTDS, with a symbol for each symbol (`mktds_coded_mktds.ML.dev.md`) | no |
| `mktds_coded_mktds.ML` | the axioms and rules of MKTDS as a coded theory, read off the pedestal (`mktds_coded_mktds.ML.dev.md`) | no |
| `mktds_own_consistency.ML` | MKTDS seen from inside, and its own consistency scheme (`mktds_coded_mktds.ML.dev.md`) | no |
| `mktds_theory_towers.ML` | series of theories that add one axiom at a time (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_metalemma_verifier.ML` | a coded theory proves each side condition that holds (`mktds_selector_proofs.ML.dev.md`) | no |
| `mktds_reader.ML` | reads `.mktds` files (`mktds_reader.ML.dev.md`) | no |
| `mktds_theory_files.ML` | `.mktds` files as libraries, and theorems between them and Standard ML (`mktds_reader.ML.dev.md`) | no |
| `library.mktds` | theorem schemes, and theorems that use them, with their proofs | no |
| `sets.mktds` | the standard library, part 1: the elements of the defined classes, subclasses, which classes are sets | no |
| `natural_numbers.mktds` | the standard library, part 2: Peano's axioms proved about omega, and theorems from them | no |
| `mktds_element_induction.mktds` | the complement of a class, and induction on the elements of sets | no |
| `mktds_system_theorems.ML` | the theorem schemes and theorems of the system: the three files above, and three proved in Standard ML | no |
| `mktds_theorems.ML` | these, and the library of selector proofs | no |
| `mktds_recorder.ML` | the pedestal with a record of the step that made each theorem | no |
| `mktds_proof_words.ML` | the recorded proofs as text for the checker written as a theory file (`../obt/checkers/mktds_checker.obt.dev.md`) | no |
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
- `[WHY]` `rest` replaces a condition by conditions that imply it. For a scheme they can be stronger (remark in
  `docs/reference/models/mktds_model.tex`), so an instance can be missing, but none is wrong. It refuses a condition without metavariables that is false.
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

## A scheme that uses a scheme

`MKTDSSchemes.instance known a s` is the instance `a` of the scheme `s`, where `known` are the side conditions of the using scheme. The
result has only the conditions `known`, each replaced by its parts. If a condition of the proof does not follow, `MKTDS` is raised and
names it. `MKTDSTheorems.proof_of_scheme` gives the proof of a scheme of the library. A result can be used in a further scheme.

- `[WHY]` The proof of `s` is run again for the instance, with `known` given from the start. The pedestal cannot remove a condition with
  metavariables from a finished theorem: `discharge` wants a condition without metavariables, and no other rule removes one. But a
  rule adds no condition that follows from those already there.
- So `s` must be a proof made with the rules of `MKTDSSchemes`, not only a `thm`.
- No metalemma is proved here. The conditions inside the proof are decided by the pedestal, as in every step by a rule. The conditions of
  the result are proved by metalemmas when an instance without metavariables is used (`discharge_all`).
- `axiom` decides its conditions without `known`. The two axioms of comprehension are therefore taken at `x` and instantiated by `allE`.
  For `leibniz` this is not possible: if t is free for x in P only because x is not free in P, the condition stays and the instance is refused.
- The rule that is missing in the pedestal for a finished `thm`: remove a condition c if `rest` finds that it follows from the other
  conditions of the theorem. With it no proof would have to be run again, and the limit at `leibniz` would go away. It is not added: it
  changes the trusted file, and a use of a scheme would then drop a condition without a metalemma.

## Metalemmas of several conditions

- `MKTDSSideConditions.metalemma_of_all cs` is one theorem, the conjunction of the formulas of the conditions `cs`. `discharge_by` takes its
  members and removes the condition of each; `discharge_all` does both. The pedestal knows only `discharge`, for one condition.
- The proofs share their parts: a `prover` remembers each fact about a pair of names or a part of a formula, and uses it again.
- `metalemma_scheme given cs` is a metalemma for conditions with metavariables: for all codes, the conditions `given` imply the conditions
  `cs`. `at_instance` gives the metalemma of an instance from it, and proves only the conditions `given`. It is refused if a condition of
  `cs` follows only by a distinction of cases (x is y, or not), or from the fact that something is a code, as in "x is free for x in P".
- `[WHY]` It does not remove a condition from a scheme, because the pedestal has no such rule. A scheme without the conditions of the
  schemes it uses is made by `MKTDSSchemes.instance` (above).
