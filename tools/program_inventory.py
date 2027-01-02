#!/usr/bin/env python3
"""Inventory of program/**.ML (except the MKTD1A theory library): the role of each file and what actually loads it (#8119).

Roles are stated once in ROLES below; "loaded by" is computed by following `use "..."`
statements (comments skipped) from the real entry points: the gate (tools/verify_pedestals.sh),
the site exports (program/<system>/site/export_<SYSTEM>.ML), the master loader all_obelisk_modules.ML, and
the scripts of tests/, tools/ and program/ that name a file.

  python3 tools/program_inventory.py           # write docs/generated/PROGRAM_FILES.md
  python3 tools/program_inventory.py --check   # exit 1 if a file has no role or no loader
"""
import functools
import glob
import os
import re
import subprocess
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PROG = os.path.join(REPO, "program")
OUT = os.path.join(REPO, "docs", "generated", "PROGRAM_FILES.md")
# [WHY] program/ has one folder per system (nbgt, base, mktd1, mktd2, mktd3) and zfct, rocq, lean, plus shared/,
# obt/, bridge/, site/ and experiments/ (program/README.md). The MKTD1A theory library
# (mktd1/library/, its own order files) is described in program/README.md instead of row by row.
UNLISTED = ("program/mktd1/library/",)

# [WHY] One place for the role of every top-level program file; the table is generated.
ROLES = {
    # theory files (program/obt/obt_type_checker.ML.dev.md)
    "obt/obt_type_checker.ML": ("tool", "checks a theory file (.obt) by the rules the file declares; loads nothing"),
    "obt/obt_fill.ML": ("tool", "finds the arguments that a proof of a theory file leaves out; the type checker gets the complete proof"),
    "obt/obt_files.ML": ("tool", "checks a theory file after the rules, definitions and statements of the files it uses"),
    "obt/obt_labels.ML": ("tool", "the labels 'discouraged' of a theory file, and the names that its proofs cite"),
    "obt/obt_extract.ML": ("tool", "writes a theory file as an SML program"),
    "obt/obt_runtime.ML": ("tool", "the values of the programs that obt_extract.ML writes"),
    "obt/obt_extract_typed.ML": ("tool", "writes the program of a theory file with SML types, the usual translation"),
    "obt/obt_typed_runtime.ML": ("tool", "the values of the programs that obt_extract_typed.ML writes, and the terminal"),
    "obt/obt_console.ML": ("tool", "runs the program of a theory file in a terminal"),
    "obt/obt_left_sides.ML": ("tool", "refuses the rules of a theory file that its extracted program would compute differently"),
    "obt/obt_termination.ML": ("tool", "termination checker: which functions of a theory file certainly end"),
    "obt/obt_warnings.ML": ("tool", "warns about computation rules of an accepted theory file: a missing case, two rules that may disagree"),
    # NBGT (program/nbgt/nbgt_pedestal.ML.dev.md)
    "nbgt/nbgt_pedestal.ML": ("pedestal", "NBGT pedestal: language, axioms and rules of NBG + Tarski"),
    "nbgt/nbgt_deduction.ML": ("library", "NBGT recorded Hilbert proofs and derived rules"),
    "nbgt/nbgt_theorems.ML": ("library", "NBGT: the theorems of theorems.nbgt"),
    "nbgt/nbgt_reader.ML": ("library", "NBGT reader of theorems.nbgt, proofs in natural deduction as text"),
    "nbgt/nbgt_print.ML": ("generator", "NBGT formulas as text"),
    # MKTDS (program/mktds/mktds_pedestal.ML.dev.md)
    "mktds/mktds_pedestal.ML": ("pedestal", "MKTDS pedestal: named syntax, side conditions, definitions, axioms, rules, use of theorem schemes"),
    "mktds/mktds_axioms_used.ML": ("generator", "MKTDSPedestal with the axioms that each theorem depends on, for the pages"),
    "mktds/mktds_all.ML": ("library", "loads the libraries of MKTDS"),
    "mktds/mktds_print.ML": ("generator", "MKTDS formulas and side conditions as text"),
    "mktds/mktds_deduction.ML": ("library", "MKTDS derived rules, and the normal form without definitions"),
    "mktds/mktds_reasons.ML": ("library", "MKTDS the reason 'by' of .mktds files: a step that follows from the facts named (untrusted search)"),
    "mktds/mktds_coded_reasons.ML": ("library", "MKTDS the reason 'derived by' of .mktds files: a step inside a coded theory, by classical propositional logic (untrusted search)"),
    "mktds/mktds_schemes.ML": ("library", "MKTDS theorem schemes that use theorem schemes, with derived side conditions"),
    "mktds/mktds_base_recorder.ML": ("library", "BasePedestal with a record of each proof, for MKTDS"),
    "mktds/mktds_base_proofs.ML": ("library", "the pedestal and theorems of BASE, loaded with that record, as one library"),
    "mktds/mktds_from_base.ML": ("library", "proves theorems of BASE again in MKTDS from the record"),
    "mktds/mktds_set_facts.ML": ("library", "MKTDS sets, pairs and the empty class, for the side conditions"),
    "mktds/mktds_side_conditions.ML": ("library", "proves in MKTDS that side conditions hold"),
    "mktds/mktds_prover.ML": ("library", "MKTDS proof steps that search or rewrite: propositional logic, instances, definitions"),
    "mktds/mktds_proof_codes.ML": ("library", "MKTDS proofs of a coded theory as sets, and derivations inside such a theory"),
    "mktds/mktds_proof_steps.ML": ("library", "MKTDS proof steps and terms that many libraries of coded theories use"),
    "mktds/mktds_selector_proofs.ML": ("library", "MKTDS serial properties, selector proofs and provability operators, after S. Artemov"),
    "mktds/mktds_set_induction.ML": ("library", "MKTDS members of classes, and induction on the elements of sets"),
    "mktds/mktds_truth_classes.ML": ("library", "MKTDS examples that satisfy the hypotheses of mktds_selector_proofs.ML"),
    "mktds/mktds_explicit_selectors.ML": ("library", "MKTDS the consistency results with explicit selectors: 's(x) is a proof of e(x)'"),
    "mktds/mktds_arithmetic.ML": ("library", "MKTDS Peano arithmetic as a coded theory: language, axioms, instances"),
    "mktds/mktds_arithmetic_equations.ML": ("library", "MKTDS Peano arithmetic decides each equation between closed terms"),
    "mktds/mktds_arithmetic_bounds.ML": ("library", "MKTDS Peano arithmetic decides a bounded quantifier if it decides the instances"),
    "mktds/mktds_arithmetic_laws.ML": ("library", "MKTDS Peano arithmetic proves the laws of + and * for closed terms; a procedure uses them"),
    "mktds/mktds_arithmetic_divisibility.ML": ("library", 'MKTDS "divides" and "is invertible" about closed terms, for the names of finite sets'),
    "mktds/mktds_arithmetic_sets.ML": ("library", "MKTDS each finite set of numerals is named by two numbers, by divisibility"),
    "mktds/mktds_named_sets.ML": ("library", "MKTDS each finite set of numerals is named by two numbers"),
    "mktds/mktds_arithmetic_numbers.ML": ("library", "MKTDS the numbers of coded formulas and proofs"),
    "mktds/mktds_substitution_values.ML": ("library", "MKTDS a substitution in a code has one result"),
    "mktds/mktds_tree_programs.ML": ("library", "MKTDS primitive recursive functions on trees; a primitive recursive selector for Peano arithmetic"),
    "mktds/mktds_arithmetic_model.ML": ("library", "MKTDS Peano arithmetic is consistent, by its standard model"),
    "mktds/mktds_arithmetic_search.ML": ("library", "MKTDS Peano arithmetic decides 'the least number with r has q'"),
    "mktds/mktds_proof_rules.ML": ("library", "MKTDS how names, terms, substitutions and proofs are built, read backwards"),
    "mktds/mktds_arithmetic_values.ML": ("library", "MKTDS numerals put for the variables of a code, by an environment"),
    "mktds/mktds_arithmetic_truth.ML": ("library", "MKTDS truth of a formula in an environment, as provability in PA"),
    "mktds/mktds_arithmetic_formulas.ML": ("library", "MKTDS what a given formula with bounded quantifiers says"),
    "mktds/mktds_tree_order.ML": ("library", "MKTDS the number of a part of a tree is smaller"),
    "mktds/mktds_added_axioms.ML": ("library", "MKTDS a coded theory with a class of axioms, and the deduction theorem for it"),
    "mktds/mktds_set_theory.ML": ("library", "MKTDS ZF with the numbers of PA as a coded theory"),
    "mktds/mktds_judgements.ML": ("library", "MKTDS 89 rules for judgements about names, terms and proofs of PA"),
    "mktds/mktds_judgement_rules.ML": ("library", "MKTDS each true judgement comes from smaller ones by a rule"),
    "mktds/mktds_tree_proofs.ML": ("library", "MKTDS a tree that Peano arithmetic proves has a proof that is a tree"),
    "mktds/mktds_tree_codes.ML": ("library", "MKTDS terms of PA for the numbers of trees"),
    "mktds/mktds_rule_formulas.ML": ("library", "MKTDS a formula of PA for each rule"),
    "mktds/mktds_true_numbers.ML": ("library", "MKTDS one formula says 'n is the number of a true judgement'"),
    "mktds/mktds_proof_formula.ML": ("library", "MKTDS the formula 'x is the number of a proof and of its last formula'"),
    "mktds/mktds_proof_predicate.ML": ("library", "MKTDS Peano arithmetic proves or refutes each instance of that formula, as it should"),
    "mktds/mktds_diagonal_predicate.ML": ("library", "MKTDS Peano arithmetic decides which numbers are diagonal pairs of a given formula"),
    "mktds/mktds_diagonal_lemma.ML": ("library", "MKTDS formulas of Peano arithmetic have fixed points (diagonal lemma)"),
    "mktds/mktds_provability.ML": ("library", "MKTDS the provability formula of Peano arithmetic, and the first derivability condition"),
    "mktds/mktds_fresh_names.ML": ("library", "MKTDS names that a code does not use"),
    "mktds/mktds_complete_extensions.ML": ("library", "MKTDS what is in each complete extension of PA is a theorem of PA"),
    "mktds/mktds_extension_values.ML": ("library", "MKTDS codes with values put for their variables"),
    "mktds/mktds_extension_points.ML": ("library", "MKTDS the numbers of a complete extension form a model of PA"),
    "mktds/mktds_extension_truth.ML": ("library", "MKTDS what a formula of PA says about these numbers"),
    "mktds/mktds_extension_arithmetic.ML": ("library", "MKTDS arithmetic and induction for these numbers"),
    "mktds/mktds_extension_steps.ML": ("library", "MKTDS what 'a rule leads to n' says there"),
    "mktds/mktds_extension_certificates.ML": ("library", "MKTDS certificates there: they exist for each number and agree"),
    "mktds/mktds_extension_truths.ML": ("library", "MKTDS the true numbers there, and the rules that lead to them"),
    "mktds/mktds_extension_order.ML": ("library", "MKTDS the number of a part is smaller, there"),
    "mktds/mktds_extension_rules.ML": ("library", "MKTDS the 89 rules lead from true numbers to true numbers"),
    "mktds/mktds_extension_inversion.ML": ("library", "MKTDS induction along the rules"),
    "mktds/mktds_extension_proofs.ML": ("library", "MKTDS true statements about trees, substitutions and proofs"),
    "mktds/mktds_extension_quotations.ML": ("library", "MKTDS each number of a tree has one quotation there"),
    "mktds/mktds_extension_trees.ML": ("library", "MKTDS the numbers of true statements about given trees are true there"),
    "mktds/mktds_extension_provability.ML": ("library", "MKTDS what the provability formula says there, and the second derivability condition"),
    "mktds/mktds_extension_substitution.ML": ("library", "MKTDS substitutions and quotations of given terms, there"),
    "mktds/mktds_extension_reflection.ML": ("library", "MKTDS PA proves each rule, as a formula"),
    "mktds/mktds_extension_rules_provable.ML": ("library", "MKTDS the rules lead from reflected numbers to reflected numbers"),
    "mktds/mktds_extension_true_numbers.ML": ("library", "MKTDS each true number is reflected"),
    "mktds/mktds_extension_conditions.ML": ("library", "MKTDS each true number is reflected, and the third derivability condition"),
    "mktds/mktds_extension_numerals.ML": ("library", "MKTDS numerals for all numbers there, also those that no numeral of PA names"),
    "mktds/mktds_extension_numeral_sums.ML": ("library", "MKTDS each number there has one numeral, and PA proves sums, products and differences of numerals"),
    "mktds/mktds_extension_named.ML": ("library", "MKTDS closed terms there as names of numbers"),
    "mktds/mktds_extension_tuples.ML": ("library", "MKTDS PA decides for each numeral if it is the number of a tuple"),
    "mktds/mktds_extension_smaller.ML": ("library", "MKTDS the logic of PA inside a complete extension, and the true numbers below n"),
    "mktds/mktds_extension_refutation.ML": ("library", "MKTDS PA refutes each step of a rule to a number that is not true"),
    "mktds/mktds_refuted_steps.ML": ("library", "MKTDS PA refutes each step to a number that is not true, one theorem for each rule"),
    "mktds/mktds_extension_search.ML": ("library", "MKTDS PA refutes each number that is not true, at its numeral"),
    "mktds/mktds_extension_instances.ML": ("library", "MKTDS PA proves true numbers and refutes others at each name, and generalises there"),
    "mktds/mktds_extension_open_formulas.ML": ("library", "MKTDS the formula 'a is provable at the numeral of n', for a formula a with the free variable n"),
    "mktds/mktds_extension_sets.ML": ("library", "MKTDS a formula describes a finite set there, up to any bound"),
    "mktds/mktds_extension_assignments.ML": ("library", "MKTDS a number there gives values to variables"),
    "mktds/mktds_extension_term_values.ML": ("library", "MKTDS the value of a term at a coded assignment, as a formula of PA"),
    "mktds/mktds_extension_matching.ML": ("library", "MKTDS coded and given assignments, and the terms that have the same value at both"),
    "mktds/mktds_extension_sentences.ML": ("library", "MKTDS sentences mean the same there at each assignment"),
    "mktds/mktds_iteration.ML": ("library", "MKTDS A(0) = a and A(n + 1) = f(A(n)), for an operation f on classes"),
    "mktds/mktds_truth_definitions.ML": ("library", "MKTDS the formula 'the formula of level n with the number f is true at the assignment e'"),
    "mktds/mktds_extension_truth_clauses.ML": ("library", "MKTDS Tarski's conditions for the truth definitions, there"),
    "mktds/mktds_extension_definable_truth.ML": ("library", "MKTDS the truth definition n is the truth of the formulas of level n, there"),
    "mktds/mktds_partial_truth.ML": ("library", "MKTDS PA proves that truth definition n is right for the sentences of level n"),
    "mktds/mktds_extension_conclusions.ML": ("library", "MKTDS a number there is a proof of one formula at most"),
    "mktds/mktds_contentual_proofs.ML": ("library", "MKTDS PA proves that what a given proof proves is true, so it is not falsity"),
    "mktds/mktds_inner_examples.ML": ("library", "MKTDS PA proves for all trees x at once that an explicit term is a proof of 'x implies not not x'"),
    "mktds/mktds_inner_schemes.ML": ("library", "MKTDS a strong proof gives a selector that PA verifies, a primitive recursive function"),
    "mktds/mktds_invariant_statements.ML": ("library", "MKTDS the four formulas by which PA verifies the selector for all proofs, for a formula letter"),
    "mktds/mktds_invariant_assignments.ML": ("library", "MKTDS assignments there that give one value to each name, and their updates"),
    "mktds/mktds_invariant_terms.ML": ("library", "MKTDS term points there have one value; absent variables and substitution in terms"),
    "mktds/mktds_invariant_steps.ML": ("library", "MKTDS PA proves that the invariant starts, goes up and is kept"),
    "mktds/mktds_invariant_shapes.ML": ("library", "MKTDS true judgements about absence and substitution there, taken apart by the shape of the formula"),
    "mktds/mktds_invariant_values.ML": ("library", "MKTDS values there of numbers that need not be terms"),
    "mktds/mktds_invariant_formulas.ML": ("library", "MKTDS truth there does not depend on absent variables, and agrees with substitution"),
    "mktds/mktds_invariant_axioms.ML": ("library", "MKTDS each axiom of PA is true there by a formula that meets Tarski's conditions"),
    "mktds/mktds_invariant_conclusions.ML": ("library", "MKTDS PA proves: if t meets Tarski's conditions up to n, n is no proof of falsity"),
    "mktds/mktds_letter_templates.ML": ("library", "MKTDS terms with one hole that show how a proof is built around a formula, and their values there"),
    "mktds/mktds_letter_substitution.ML": ("library", "MKTDS the template of a formula with its letter replaced, by recursion on codes"),
    "mktds/mktds_letter_images.ML": ("library", "MKTDS the image of a formula there, with a formula point put for the letter"),
    "mktds/mktds_letter_symbols.ML": ("library", "MKTDS the images of the symbols of PA, one lemma for each"),
    "mktds/mktds_letter_absence.ML": ("library", "MKTDS absent variables of images"),
    "mktds/mktds_letter_puts.ML": ("library", "MKTDS images agree with substitution"),
    "mktds/mktds_letter_proofs.ML": ("library", "MKTDS from a proof in PA with the letter, a template of proofs for each formula put for it"),
    "mktds/mktds_letter_statements.ML": ("library", "MKTDS templates of proofs for the four statements of the invariant"),
    "mktds/mktds_letter_formulas.ML": ("library", "MKTDS which formulas may be put for the letter"),
    "mktds/mktds_letter_inner_formulas.ML": ("library", "MKTDS the same condition said inside PA"),
    "mktds/mktds_inner_runs.ML": ("library", "MKTDS runs of programs there: one lemma for each step, and one result at most"),
    "mktds/mktds_inner_run_values.ML": ("library", "MKTDS PA proves that each primitive recursive program has exactly one result for each tree"),
    "mktds/mktds_inner_programs.ML": ("library", "MKTDS a program for each template and each explicit term about trees, there"),
    "mktds/mktds_inner_recursion.ML": ("library", "MKTDS a program that goes along a numeral step by step, there"),
    "mktds/mktds_uniform_steps.ML": ("library", "MKTDS the start, the step and the end of the selector's recursion, there"),
    "mktds/mktds_uniform_selector.ML": ("library", "MKTDS one primitive recursive selector for the consistency of PA, verified in PA for all x"),
    "mktds/mktds_two_sequences.ML": ("library", "MKTDS two sequences of classes, each defined from the other"),
    "mktds/mktds_formula_levels.ML": ("library", "MKTDS the levels of the formulas of PA: the Sigma_n and the Pi_n formulas"),
    "mktds/mktds_quantifier_prefix.ML": ("library", "MKTDS a formula with n quantifiers before it, by turns 'for some' and 'for all', and its level"),
    "mktds/mktds_prefix_truth.ML": ("library", "MKTDS what a formula with n quantifiers before it says in a complete extension"),
    "mktds/mktds_evaluation_formulas.ML": ("library", "MKTDS the Sigma_1 formula 'the formula with this number has the value 1 at this list of values, after these moves'"),
    "mktds/mktds_evaluation_steps.ML": ("library", "MKTDS what the formulas for evaluations say in a complete extension"),
    "mktds/mktds_evaluation_joins.ML": ("library", "MKTDS evaluations of a complete extension joined to one, with one more entry"),
    "mktds/mktds_evaluation_values.ML": ("library", "MKTDS in a complete extension an entry is in some evaluation exactly if a rule makes it from such entries"),
    "mktds/mktds_evaluation_conditions.ML": ("library", "MKTDS for each kind of term and formula: when an evaluation of a complete extension gives it a value"),
    "mktds/mktds_values_agreement.ML": ("library", "MKTDS only the values of its free variables matter for a code"),
    "mktds/mktds_evaluation_truth.ML": ("library", "MKTDS in a complete extension the evaluations give a bounded formula the value 1 if it is true and 0 if not"),
    "mktds/mktds_evaluation_bounded.ML": ("library", "MKTDS in a complete extension each bounded formula has one of the values 1 and 0"),
    "mktds/mktds_evaluation_levels.ML": ("library", "MKTDS in a complete extension a Sigma_n or Pi_n formula is true exactly if its winning moves are a win"),
    "mktds/mktds_sigma_truth.ML": ("library", "MKTDS the truth formulas for the levels Sigma_n and Pi_n"),
    "mktds/mktds_pi_truth_level.ML": ("library", "MKTDS the truth formula for Pi_n is a Pi_(n+1) formula, for n > 0"),
    "mktds/mktds_variable_lists.ML": ("library", "MKTDS terms of PA that list variables with their names"),
    "mktds/mktds_variable_list_values.ML": ("library", "MKTDS in a complete extension the value of a list of variables gives the values of the variables"),
    "mktds/mktds_sigma_truth_in_arithmetic.ML": ("library", "MKTDS PA proves Tarski's condition for each Sigma_n and each Pi_n formula, with free variables"),
    "mktds/mktds_explicit_proofs.ML": ("library", "MKTDS proofs in PA that are written out as terms, also below quantifiers, and their check"),
    "mktds/mktds_complete_induction.ML": ("library", "MKTDS PA proves complete induction for each formula, with the proof written out as a term"),
    "mktds/mktds_shared_programs.ML": ("library", "MKTDS one primitive recursive program for a large term"),
    "mktds/mktds_induction_selector.ML": ("library", "MKTDS a primitive recursive selector for complete induction"),
    "mktds/mktds_inner_proofs.ML": ("library", "MKTDS a check of proofs that are written out as terms, in a complete extension"),
    "mktds/mktds_inner_induction.ML": ("library", "MKTDS PA proves for all formulas at once that a term of PA is a proof of complete induction"),
    "mktds/mktds_code_numbers.ML": ("library", "MKTDS a formula of PA for the numbers of codes, and a new variable for each of them"),
    "mktds/mktds_induction_for_codes.ML": ("library", "MKTDS PA proves for each number of a code some instance of complete induction by a term of PA"),
    "mktds/mktds_chain_recursion.ML": ("library", "MKTDS two forms of recursion for programs on trees: on a chain, and on the left part of a sum"),
    "mktds/mktds_polynomials.ML": ("library", "MKTDS polynomials as terms of PA, and their Horner form"),
    "mktds/mktds_horner_programs.ML": ("library", "MKTDS programs for a number times a polynomial in Horner form, with proofs in PA"),
    "mktds/mktds_horner_sums.ML": ("library", "MKTDS a program that adds two polynomials in Horner form, with proofs in PA"),
    "mktds/mktds_polynomial_forms.ML": ("library", "MKTDS programs from a polynomial to its Horner form and back, with proofs in PA"),
    "mktds/mktds_polynomial_products.ML": ("library", "MKTDS the product of two polynomials is a polynomial, with a primitive recursive selector"),
    "mktds/mktds_inner_polynomials.ML": ("library", "MKTDS a formula of PA for the numbers of polynomials, and the four rules that build them"),
    "mktds/mktds_inner_polynomial_laws.ML": ("library", "MKTDS inductions over polynomials in a complete extension, and laws of PA at terms with the variable x"),
    "mktds/mktds_inner_polynomial_sums.ML": ("library", "MKTDS sums and multiples of polynomials in a complete extension"),
    "mktds/mktds_inner_products.ML": ("library", "MKTDS products of polynomials in a complete extension"),
    "mktds/mktds_inner_product_selector.ML": ("library", "MKTDS PA proves that products of polynomials are polynomials, and that a selector gives them"),
    "mktds/mktds_recognised_polynomials.ML": ("library", "MKTDS a term is a polynomial exactly if PA proves the formula for its number"),
    "mktds/mktds_symbol_programs.ML": ("library", "MKTDS trees and programs for terms with many symbols: each symbol is opened once"),
    "mktds/mktds_truth_program_statements.ML": ("library", "MKTDS one program for the proofs of Proposition 1: what its parts must do"),
    "mktds/mktds_rule_programs.ML": ("library", "MKTDS for each derivation from premises one program that makes a proof in PA from proofs of the premises"),
    "mktds/mktds_program_instances.ML": ("library", "MKTDS one program for all instances of a theorem of PA"),
    "mktds/mktds_truth_clauses.ML": ("library", "MKTDS programs that prove the values of 0, successors, sums, products and falsity"),
    "mktds/mktds_unique_values.ML": ("library", "MKTDS in a complete extension a term or formula has at most one value at a list"),
    "mktds/mktds_truth_recursion_statements.ML": ("library", "MKTDS the recursion along a formula with its truth proofs: what its parts must do"),
    "mktds/mktds_quantifier_rules.ML": ("library", 'MKTDS programs for generalisation, instances, and "for all" and "for some" on both sides'),
    "mktds/mktds_truth_rules.ML": ("library", "MKTDS programs for the steps of a proof that the truth formula says what a formula says"),
    "mktds/mktds_truth_prefix_facts.ML": ("library", "MKTDS PA proves what the first move does in the truth formulas"),
    "mktds/mktds_truth_connectives.ML": ("library", "MKTDS programs that prove the values of equations, implications and variables"),
    "mktds/mktds_truth_bounded.ML": ("library", 'MKTDS programs that prove the values of a bounded "for all"'),
    "mktds/mktds_truth_prefix_rules.ML": ("library", 'MKTDS programs that put "for all" and "for some" on both sides of an implication'),
    "mktds/mktds_truth_prefix_levels.ML": ("library", "MKTDS the first move below the quantifiers of the other moves, for each n"),
    "mktds/mktds_truth_prefix_renaming.ML": ("library", "MKTDS the same with other names for the bound variables"),
    "mktds/mktds_truth_prefix_instances.ML": ("library", "MKTDS the same for the number of a given formula"),
    "mktds/mktds_truth_prefix_moved.ML": ("library", "MKTDS the quantifier of the first move in front"),
    "mktds/mktds_truth_prefix_names.ML": ("library", "MKTDS which variables are free in the truth formulas"),
    "mktds/mktds_truth_prefix_loops.ML": ("library", "MKTDS programs that go along the quantifiers of the truth formulas"),
    "mktds/mktds_truth_prefix_programs.ML": ("library", "MKTDS programs that prove how the truth formulas treat quantifiers, for each n"),
    "mktds/mktds_code_recursion_cases.ML": ("library", "MKTDS what a code of a pair, of 0 and of {0} looks like"),
    "mktds/mktds_code_recursion_steps.ML": ("library", "MKTDS a recursion on trees that stores its results at the parts"),
    "mktds/mktds_code_recursion.ML": ("library", "MKTDS recursion along codes of terms and formulas"),
    "mktds/mktds_code_recursion_values.ML": ("library", "MKTDS a program that compares two names, with a proof in PA if they differ"),
    "mktds/mktds_code_recursion_beginnings.ML": ("library", "MKTDS a program that sees if a formula begins with a quantifier, with a proof in PA if not"),
    "mktds/mktds_code_recursion_expressions.ML": ("library", 'MKTDS the formulas of all levels are made of variables, terms, equations, implications and "for all"'),
    "mktds/mktds_code_recursion_names.ML": ("library", "MKTDS a program that lists the names of all variables of a formula"),
    "mktds/mktds_list_programs_members.ML": ("library", "MKTDS lists of names, their terms, and what they say of the values"),
    "mktds/mktds_list_programs_recursion.ML": ("library", "MKTDS recursion along a list of names"),
    "mktds/mktds_list_programs_terms.ML": ("library", 'MKTDS programs for the term of a list and for "the list gives each variable its value"'),
    "mktds/mktds_list_programs_rules.ML": ("library", "MKTDS rules for the values of a list"),
    "mktds/mktds_list_programs_changes.ML": ("library", "MKTDS a longer list still gives the names their values, with a proof"),
    "mktds/mktds_list_programs_values.ML": ("library", "MKTDS programs that prove which values a list gives"),
    "mktds/mktds_truth_recursion_steps_tools.ML": ("library", "MKTDS tools for the steps of the recursion along a formula"),
    "mktds/mktds_truth_recursion_steps.ML": ("library", "MKTDS programs that prove the values of terms, equations and implications, from the proofs for their parts"),
    "mktds/mktds_truth_recursion_steps_levels.ML": ("library", "MKTDS programs that go from one level of the truth formulas to the next"),
    "mktds/mktds_truth_recursion_steps_quantifiers.ML": ("library", "MKTDS programs that go from a formula to this formula with a quantifier, at its level"),
    "mktds/mktds_truth_recursion_steps_bounded.ML": ("library", 'MKTDS a program that proves the values of a bounded "for all", from the proof for its formula'),
    "mktds/mktds_truth_recursion_parts.ML": ("library", "MKTDS parts of bounded formulas and of formulas of the levels Sigma_n and Pi_n"),
    "mktds/mktds_truth_recursion_parts_codes.ML": ("library", "MKTDS programs that make a code of a term or formula from codes of its parts"),
    "mktds/mktds_truth_recursion_tables.ML": ("library", "MKTDS tables of truth proofs for the levels 0 to n"),
    "mktds/mktds_truth_recursion_tables_along.ML": ("library", "MKTDS recursion along a table"),
    "mktds/mktds_truth_recursion_tables_levels.ML": ("library", "MKTDS programs that make the table for a formula, from the table for its part"),
    "mktds/mktds_truth_recursion_records.ML": ("library", "MKTDS records of a formula: what the recursion along it keeps"),
    "mktds/mktds_truth_recursion_shapes.ML": ("library", "MKTDS parts of expressions, and induction for all parts of a tree"),
    "mktds/mktds_truth_recursion_laws.ML": ("library", "MKTDS the programs that the recursion along a formula uses"),
    "mktds/mktds_truth_recursion_calls.ML": ("library", "MKTDS the tables for the three kinds of formulas"),
    "mktds/mktds_truth_recursion_programs.ML": ("library", "MKTDS for each symbol the proof of the value and of the decision"),
    "mktds/mktds_truth_recursion_tables_of_parts.ML": ("library", "MKTDS for each symbol the table of truth proofs"),
    "mktds/mktds_truth_recursion_nine_steps.ML": ("library", "MKTDS the nine steps of the recursion along a formula"),
    "mktds/mktds_truth_recursion_claim.ML": ("library", "MKTDS the induction: each formula has a right record"),
    "mktds/mktds_truth_program.ML": ("library", "MKTDS one primitive recursive function computes the proofs of Proposition 1 from n and the formula"),
    "mktds/mktds_extension_derivations.ML": ("library", "MKTDS propositional derivations inside a complete extension of PA"),
    "mktds/mktds_proof_notions.ML": ("library", 'MKTDS the codes of "t is a proof at the numeral of n" for each notion of a proof, and the notion for PA'),
    "mktds/mktds_least_proofs.ML": ("library", 'MKTDS if a formula is provable at the numeral of n, exactly one number is its least proof, for each notion of a proof'),
    "mktds/mktds_extension_set_proofs.ML": ("library", "MKTDS provability in ZF with numbers, inside a complete extension of PA"),
    "mktds/mktds_set_provability.ML": ("library", "MKTDS ZF with numbers proves its own consistency scheme"),
    "mktds/mktds_set_consistency.ML": ("library", "MKTDS ZF with numbers does not prove its consistency as one formula"),
    "mktds/mktds_program_runs.ML": ("library", "MKTDS runs of programs as trees, and proofs from the axioms that a program lists"),
    "mktds/mktds_extension_listed_proofs.ML": ("library", "MKTDS provability from the axioms that a program lists, inside a complete extension of PA"),
    "mktds/mktds_listed_provability.ML": ("library", "MKTDS PA with the axioms that a program lists proves its own consistency scheme"),
    "mktds/mktds_listed_consistency.ML": ("library", "MKTDS PA with the axioms that a program lists does not prove its consistency as one formula"),
    "mktds/mktds_listed_proof_notion.ML": ("library", 'MKTDS the notion of a proof from PA and the axioms that a program lists'),
    "mktds/mktds_listed_selector.ML": ("library", 'MKTDS the selector of the consistency scheme of PA with the axioms that a program lists is primitive recursive'),
    "mktds/mktds_provability_conditions.ML": ("library", "MKTDS PA's provability operator with fixed points, and the theorems of Loeb and Goedel for PA"),
    "mktds/mktds_open_provability.ML": ("library", "MKTDS a provability operator of PA that keeps a free variable"),
    "mktds/mktds_consistency_selector.ML": ("library", "MKTDS isProofFormula for PA, its consistency scheme, and a selector for it as a formula"),
    "mktds/mktds_program_steps.ML": ("library", "MKTDS primitive recursive programs put together from parts, with choices and recursion on numerals"),
    "mktds/mktds_proof_contexts.ML": ("library", "MKTDS programs that build proofs in PA under assumptions"),
    "mktds/mktds_decision_programs.ML": ("library", "MKTDS programs that prove or refute formulas of PA, for all inputs of a class"),
    "mktds/mktds_numeral_programs.ML": ("library", "MKTDS programs that calculate with numerals and prove what they calculate"),
    "mktds/mktds_comparison_programs.ML": ("library", "MKTDS programs that decide equations of terms and compare numerals"),
    "mktds/mktds_equation_programs.ML": ("library", "MKTDS equations between terms with values are decided"),
    "mktds/mktds_bounded_quantifiers.ML": ("library", "MKTDS the steps in PA for quantifiers up to a term, and inputs with one more value"),
    "mktds/mktds_quantifier_programs.ML": ("library", "MKTDS programs that decide formulas with bounded quantifiers"),
    "mktds/mktds_layer_programs.ML": ("library", "MKTDS programs under one more assumption about a variable"),
    "mktds/mktds_checked_programs.ML": ("library", "MKTDS a program decides code_checked(t) for a term t with a value"),
    "mktds/mktds_step_programs.ML": ("library", "MKTDS one program decides 'a rule leads to n from the smaller numbers in the set'"),
    "mktds/mktds_truth_sentences.ML": ("library", "MKTDS theorems of PA about the answers for the numbers below n"),
    "mktds/mktds_table_contexts.ML": ("library", "MKTDS the context and the inputs of the program that looks into a table"),
    "mktds/mktds_table_comparisons.ML": ("library", 'MKTDS "less than n and in the set" is decided for a number k that is not below n'),
    "mktds/mktds_table_members.ML": ("library", 'MKTDS "less than n and in the set" is decided for a number k below n, by the table'),
    "mktds/mktds_truth_tables.ML": ("library", "MKTDS one program decides a step from a table of the answers below n"),
    "mktds/mktds_truth_programs.ML": ("library", "MKTDS one program proves or refutes in PA, for each n, that n is a true number"),
    "mktds/mktds_function_programs.ML": ("library", "MKTDS programs for the values of terms of PA at numerals"),
    "mktds/mktds_numeral_sentences.ML": ("library", 'MKTDS theorems of PA about numerals, for the search for the least proof'),
    "mktds/mktds_sentence_programs.ML": ("library", 'MKTDS programs that decide sentences with numerals'),
    "mktds/mktds_closed_instances.ML": ("library", "MKTDS theorems of PA with closed terms for their variables"),
    "mktds/mktds_quotation_sizes.ML": ("library", "MKTDS a program gives a bound for the size of a quotation"),
    "mktds/mktds_least_proof_search.ML": ("library", 'MKTDS one program searches for the least proof of "n is no proof of falsity", for each notion of a proof'),
    "mktds/mktds_recursive_selector.ML": ("library", "MKTDS the selector of the consistency scheme of PA is primitive recursive"),
    "mktds/mktds_number_programs.ML": ("library", "MKTDS the usual primitive recursive functions of numbers, given by programs"),
    "mktds/mktds_number_tree_programs.ML": ("library", "MKTDS each primitive recursive function of numbers is computed by a program on trees"),
    "mktds/mktds_number_calculus.ML": ("library", "MKTDS primitive recursive functions of numbers put together from parts"),
    "mktds/mktds_number_parts.ML": ("library", "MKTDS square roots, and the two parts of the number of a pair, by primitive recursion"),
    "mktds/mktds_number_tables.ML": ("library", "MKTDS tables of values as numbers, for recursion on all smaller numbers"),
    "mktds/mktds_number_simulation.ML": ("library", "MKTDS each program on trees is a primitive recursive function on the numbers of the trees"),
    "mktds/mktds_number_functions.ML": ("library", "MKTDS functions on numerals: primitive recursion on trees and on numbers is the same"),
    "mktds/mktds_natural_numerals.ML": ("library", "MKTDS the numerals of PA with 0 and S are a copy of omega"),
    "mktds/mktds_added_axiom.ML": ("library", "MKTDS a coded theory with one more axiom, and the deduction theorem"),
    "mktds/mktds_operator_with_axiom.ML": ("library", "MKTDS provability from one more axiom satisfies the conditions of Löb"),
    "mktds/mktds_arithmetic_extensions.ML": ("library", "MKTDS PA with one more axiom proves its consistency scheme, and not its consistency"),
    "mktds/mktds_proof_number_pairs.ML": ("library", "MKTDS PA decides its proof predicate at each pair of numerals"),
    "mktds/mktds_true_provability.ML": ("library", "MKTDS if 'a is provable' is true in the standard model, PA proves a"),
    "mktds/mktds_inconsistency_scheme.ML": ("library", "MKTDS PA proves each instance of 'n is no proof that falsity is provable', and not the scheme"),
    "mktds/mktds_iterated_consistency.ML": ("library", "MKTDS the iterated consistency statements of PA are true"),
    "mktds/mktds_consistency_tower.ML": ("library", "MKTDS the union of PA, PA + Con(PA), ... is consistent"),
    "mktds/mktds_true_number_formula.ML": ("library", "MKTDS PA is right about true numbers: what it proves of a numeral holds"),
    "mktds/mktds_tree_encodings.ML": ("library", "MKTDS codes of trees, and programs that work on them"),
    "mktds/mktds_theory_listings.ML": ("library", "MKTDS section 4.1 of the paper for each class of axioms that a program lists"),
    "mktds/mktds_tower_program.ML": ("library", "MKTDS a program lists the axioms of the union of PA, PA + Con(PA), ..., which proves its own consistency scheme"),
    "mktds/mktds_set_theory_program.ML": ("library", "MKTDS a program lists the axioms of ZF with numbers, and one those of each extension by a program"),
    "mktds/mktds_quoted_language.ML": ("library", "MKTDS the code of a formula of MKTDS, with a symbol for each symbol"),
    "mktds/mktds_coded_mktds.ML": ("library", "MKTDS the axioms and rules of MKTDS as a coded theory, read off the pedestal"),
    "mktds/mktds_own_consistency.ML": ("library", "MKTDS MKTDS seen from inside, and its own consistency scheme"),
    "mktds/mktds_theory_towers.ML": ("library", "MKTDS towers of theories: each theory has one more axiom"),
    "mktds/mktds_metalemma_verifier.ML": ("library", "MKTDS verifier: a coded theory proves each side condition that holds"),
    "mktds/mktds_recorder.ML": ("tool", "MKTDSPedestal with a record of the step that made each theorem, for the export of the proofs"),
    "mktds/mktds_proof_words.ML": ("tool", "MKTDS proofs exported to the checker that is written as a theory file (obt/checkers/mktds_checker.obt)"),
    "mktds/mktds_proof_parts.ML": ("tool", "MKTDS proofs of the whole library exported in parts, for tools/check_mktds_library_in_obt.py"),
    "mktds/mktds_system_theorems.ML": ("library", "MKTDS theorem schemes and theorems of the system: library.mktds, and three proved in SML"),
    "mktds/mktds_theory_files.ML": ("library", "MKTDS .mktds files as libraries, and theorems between them and Standard ML"),
    "mktds/mktds_syntax.ML": ("front end", "words, terms, formulas and definitions of .mktds files, for mktds_reader.ML"),
    "mktds/mktds_reader.ML": ("front end", "reads .mktds files and checks each step through the MKTDS pedestal"),
    "mktds/mktds_theorems.ML": ("library", "MKTDS theorem schemes and theorems: those of the system, and the library of selector proofs"),
    # BASE (program/base/base_pedestal.ML.dev.md)
    "base/base_pedestal.ML": ("pedestal", "BASE pedestal: language, axioms and rules of MK + Tarski with metavariables"),
    "base/base_deduction.ML": ("library", "BASE derived rules: natural deduction"),
    "base/base_theorems.ML": ("library", "BASE: comprehension, on which the proof searches are built"),
    "base/base_syntax.ML": ("library", "parser of theories/*.base: from a text to its declarations"),
    "base/base_reader.ML": ("library", "BASE reader of theories/*.base, definitions and proofs as text"),
    "base/base_axioms_used.ML": ("generator", "BasePedestal with the axioms that each theorem depends on, for the pages"),
    "base/base_recorder.ML": ("tool", "BASE pedestal, derived rules and proof search with a record of each proof, for base_rocq.ML"),
    "base/base_proof_words.ML": ("tool", "BASE theorems exported to the checker that is written as a theory file (obt/checkers/base_checker.obt)"),
    "base/base_rocq.ML": ("tool", "BASE theorems exported to the proof checker Rocq"),
    "base/base_rocq_files.ML": ("tool", "BASE: the list of the theorems that are checked in Rocq (all)"),
    "base/base_trees.ML": ("library", "BASE natural deduction with proof terms, compiled to pedestal steps"),
    "base/base_inference.ML": ("library", "BASE model of inference: formulas, derivability and theorems about them"),
    "base/base_prover.ML": ("library", "BASE proof search: a tableau replayed through the pedestal"),
    "base/class_prover.ML": ("library", "proof search for BASE and NBGT; every result is a theorem of the pedestal"),
    "base/base_library.ML": ("library", "BASE for the proof search of class_prover.ML, and the list of proved theorems"),
    "base/base_pairs.ML": ("library", "BASE: the theorems of theories/pairs.base for the proofs that a program makes"),
    "base/base_files.ML": ("library", "BASE: the theorems by the file that proves them, for the pages"),
    "base/base_print.ML": ("generator", "BASE formulas as text"),
    "bridge/assistant.ML": ("tool", "MKTD3 entry point: pedestal, library, .mktd3 front end and bridge; compiles .mktd3 programs"),
    # MKTD3 pedestal (trusted base, FACTBOOK section 13)
    "obt/checkers/proof_words.ML": ("tool", "proofs as text for the checkers that are written as theory files"),
    "mktd1/mktd1a_proof_words.ML": ("tool", "MKTD1A library exported to the checker that is written as a theory file (obt/checkers/mktd1a_checker.obt)"),
    "nbgt/nbgt_proof_words.ML": ("tool", "NBGT proofs exported to the checker that is written as a theory file (obt/checkers/nbgt_checker.obt)"),
    "mktd2/mktd2_proof_words.ML": ("tool", "MKTD2 entries exported to the checker that is written as a theory file (obt/checkers/mktd2_checker.obt)"),
    "mktd3/mktd3_proof_words.ML": ("tool", "MKTD3 library exported to the checker that is written as a theory file (obt/checkers/mktd3_checker.obt)"),
    "mktd3/pedestal/mktd3_pedestal.ML": ("pedestal", "MKTD3 pedestal: loads its files in order"),
    "mktd3/pedestal/dependent_syntax.ML": ("pedestal", "MKTD3 pedestal: terms and contexts"),
    "mktd3/pedestal/dependent_substitution.ML": ("pedestal", "MKTD3 pedestal: free variables, substitution, alpha-equivalence"),
    "mktd3/pedestal/dependent_reduction.ML": ("pedestal", "MKTD3 pedestal: evaluation and normalization"),
    "mktd3/pedestal/dependent_definitions.ML": ("pedestal", "MKTD3 pedestal: the registered definitions and their unfolding"),
    "mktd3/pedestal/dependent_eval.ML": ("pedestal", "MKTD3 pedestal: definitional equality"),
    "mktd3/pedestal/dependent_typechecker.ML": ("pedestal", "MKTD3 pedestal: the type checker"),
    "mktd1/main/all.ML": ("pedestal", "loads the MKTD1A pedestal (mktd1/pedestal/) and library (mktd1/library/)"),
    # libraries: statements and proofs, checked when loaded
    "mktd3/library/library_base.ML": ("library", "types of the pedestal symbols, proof combinators and proof search"),
    "mktd3/library/verified_theorems.ML": ("library", "reads the MKTD3 records from mktd3/theories/library.mktd3"),
    "mktd3/library/demo_types.ML": ("library", "MKTD3 demonstration statements as types (gate step m2)"),
    "mktd3/library/nbg_quat_ext.ML": ("library", "proof expressions: quotation schemas"),
    "mktd3/library/nbg_quat_stage3.ML": ("library", "proof expressions: quotation and antiquotation stage III"),
    "mktd3/library/peano_inductive_recursion.ML": ("library", "MKTD3 checks of arithmetic over a primitive Nat"),
    # untrusted front ends: their output is checked by a pedestal
    "mktd1/theories/mktd1_reader.ML": ("front end", "reads .mktd1 files and checks each lemma through the MKTD1A pedestal (PLAN 12)"),
    "mktd1/theories/mktd1_session.ML": ("front end", "./obelisk session: reads a .mktd1 proof step by step and answers what is known and left to show (PLAN 8)"),
    "mktd3/surface/proof_expressions.ML": ("front end", "proof expressions and their type inference (untrusted)"),
    "mktd3/surface/proof_expression_reader.ML": ("front end", "reader of the proof-expression notation of .mktd3 files"),
    "mktd3/surface/proof_expression_to_pedestal.ML": ("front end", "translator from proof expressions to pedestal terms"),
    "mktd3/surface/proof_expression_tactics.ML": ("front end", "tactic combinators on ProofExpressions"),
    "bridge/variant_bridge.ML": ("front end", "translation between MKTD1A and MKTD3 displays (moves no proofs)"),
    "mktd3/odl/dependent_lexer.ML": ("front end", "ODL lexer"),
    "mktd3/theories/theory_reader.ML": ("front end", "reader of MKTD3 terms: the exported theory text and the .mktd3 term layer"),
    "mktd3/theories/theory_source.ML": ("front end", "gives the texts of the .mktd3 files; the SML bundle has the texts in it instead"),
    "mktd3/theories/pedestal_term_reader.ML": ("front end", "reads the .mktd3 files of the MKTD3 library: abbreviations, sections, theorems, proofs by search"),
    "shared/libs/repetitions.ML": ("generator", "the repeated patterns of a theory, for a view of its terms (tools/repetitions.py)"),
    "mktd3/theories/nbg_repetitions.ML": ("generator", "the repeated patterns and proof fragments of the MKTD3 .mktd3 library (tools/repetitions.py)"),
    "obt/obt_repetitions.ML": ("generator", "the repeated patterns of a theory file (tools/repetitions.py)"),
    "mktd3/theories/fact_sources.ML": ("generator", "the facts MKTD3 proves outside its .mktd3 library, with their counterparts (tools/repetitions.py --sources)"),
    "mktd1/site/mktd1_proof_repetitions.ML": ("generator", "the repeated proof fragments of the MKTD1A named theorems (tools/repetitions.py --mktd1)"),
    "mktd3/theories/library_to_obt.ML": ("generator", "writes the MKTD3 library as a theory file (.obt)"),
    "mktd3/theories/term_to_obt.ML": ("generator", "writes pedestal terms in the notation of theory files (.obt)"),
    "mktd3/theories/mktd3_to_obt.ML": ("generator", "writes a .mktd3 file as a theory file (.obt) with the rules it uses"),
    "mktd3/theories/export_theory_file.ML": ("generator", "prints the MKTD3 records as theory-file text"),
    "mktd3/theories/check_theory_roundtrip.ML": ("tool", "checks that the exported theory file reads back to the same records"),
    "mktd3/odl/dependent_parser.ML": ("front end", "ODL parser"),
    "mktd3/odl/dependent_computation.ML": ("front end", "inspection of computational normal forms (ODL bootstrap, paused)"),
    "mktd3/odl/odl_module.ML": ("front end", "Checked ODL module loader, entry inspection and numeric interpretation"),
    "mktd3/odl/obelisk_compiler.ML": ("front end", "ODL declaration reports and extraction of one numeric entry by normalisation"),
    "mktd3/compiler/compiler_ir.ML": ("compiler", "typed intermediate language of the ODL compiler"),
    "mktd3/compiler/compiler_erasure.ML": ("compiler", "erases the types and proofs of checked ODL definitions"),
    "mktd3/compiler/compiler_lifting.ML": ("compiler", "recursors become recursive functions; removes dead code"),
    "mktd3/compiler/compiler_printer.ML": ("compiler", "prints Standard ML or CakeML"),
    "mktd3/compiler/compiler_driver.ML": ("compiler", "runs the passes of the ODL compiler"),
    # generators: read the libraries, write HTML / JSON / text
    "shared/html/export_common.ML": ("generator", "pedestal-pass gate and timer of the site exports"),
    "nbgt/site/export_NBGT.ML": ("generator", "NBGT site export entry point (tools/export_site.sh)"),
    "mktds/site/export_MKTDS.ML": ("generator", "MKTDS site export entry point (tools/export_site.sh)"),
    "mktds/site/library_rows.ML": ("generator", "the rows of the library Selector proofs over MKTDS, for tools/library_outlines.py"),
    "mktds/site/mktds_signs.ML": ("generator", "where the signs, letters and words of a statement of MKTDS lead"),
    "mktds/site/MKTDS_html_generator.ML": ("generator", "the MKTDS pages and data files"),
    "mktd1/site/export_MKTD1A.ML": ("generator", "MKTD1A site export entry point (tools/export_site.sh)"),
    "mktd2/site/export_MKTD2.ML": ("generator", "MKTD2 site export entry point (tools/export_site.sh)"),
    "mktd3/site/export_MKTD3.ML": ("generator", "MKTD3 site export entry point (tools/export_site.sh)"),
    "base/site/export_BASE.ML": ("generator", "BASE site export entry point (tools/export_site.sh)"),
    "shared/html/displayed_names.ML": ("generator", "printed formulas with names of variables written like LaTeX, as HTML and as plain text"),
    "shared/html/discouraged_fields.ML": ("generator", "the label 'usage discouraged' on the pages and in the outline of a system"),
    "shared/html/minimal_system_pages.ML": ("generator", "page layout shared by ZFCT, NBGT, MKTDS, BASE, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE and Metamath"),
    "base/site/BASE_html_generator.ML": ("generator", "the BASE pages and data files"),
    "zfct/site/export_ZFCT.ML": ("generator", "ZFCT site export entry point (tools/export_site.sh)"),
    "zfct/site/ZFCT_html_generator.ML": ("generator", "the ZFCT pages and data files, from obt/zfct.obt"),
    "obt/site/type_declarations.ML": ("generator", "the Type blocks of a theory file as entries of an outline, and the names of their rules, such as Sum.intro.1"),
    "obt/site/type_theory_pages.ML": ("generator", "the records of a type theory (ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE) or of Metamath, from its theory file"),
    "rocq/site/export_ROCQ.ML": ("generator", "ROCQ site export entry point (tools/export_site.sh)"),
    "rocq/site/ROCQ_html_generator.ML": ("generator", "the ROCQ pages and data files, from obt/rocq.obt"),
    "lean3/site/export_LEAN3.ML": ("generator", "LEAN3 site export entry point (tools/export_site.sh)"),
    "lean3/site/LEAN3_html_generator.ML": ("generator", "the LEAN3 pages and data files, from obt/lean3.obt"),
    "lean4/site/export_LEAN4.ML": ("generator", "LEAN4 site export entry point (tools/export_site.sh)"),
    "lean4/site/LEAN4_html_generator.ML": ("generator", "the LEAN4 pages and data files, from obt/lean4.obt"),
    "obt/site/lean_pages.ML": ("generator", "what the pages of LEAN3 and LEAN4 share"),
    "hott/site/export_HoTT.ML": ("generator", "HoTT site export entry point (tools/export_site.sh)"),
    "hott/site/HoTT_html_generator.ML": ("generator", "the HoTT pages and data files, from obt/hott.obt"),
    "dihott/site/export_DIHoTT.ML": ("generator", "DIHoTT site export entry point (tools/export_site.sh)"),
    "dihott/site/DIHoTT_html_generator.ML": ("generator", "the DIHoTT pages and data files, from obt/dihott.obt and obt/hott.obt"),
    "obt/site/hott_titles.ML": ("generator", "the headings of the sections of obt/hott.obt, for the pages of HoTT and DIHoTT"),
    "antt/site/export_AnTT.ML": ("generator", "AnTT site export entry point (tools/export_site.sh)"),
    "antt/site/AnTT_html_generator.ML": ("generator", "the AnTT pages and data files, from obt/antt.obt"),
    "mktd1b/site/export_MKTD1B.ML": ("generator", "MKTD1B site export entry point (tools/export_site.sh)"),
    "mktd1b/site/MKTD1B_html_generator.ML": ("generator", "the MKTD1B pages and data files, from obt/mktd1b.obt"),
    "hiobtt/site/export_HiObTT.ML": ("generator", "HiObTT site export entry point (tools/export_site.sh)"),
    "hiobtt/site/HiObTT_html_generator.ML": ("generator", "the HiObTT pages and data files, from obt/hiobtt.obt"),
    "cuagda/site/export_CuAgda.ML": ("generator", "CuAgda site export entry point (tools/export_site.sh)"),
    "cuagda/site/CuAgda_html_generator.ML": ("generator", "the CuAgda pages and data files, from obt/cuagda.obt"),
    "simplextt/site/export_SimplexTT.ML": ("generator", "SimplexTT site export entry point (tools/export_site.sh)"),
    "simplextt/site/SimplexTT_html_generator.ML": ("generator", "the SimplexTT pages and data files, from obt/simplextt.obt and the files it uses"),
    "isabelle/site/export_ISABELLE.ML": ("generator", "ISABELLE site export entry point (tools/export_site.sh)"),
    "isabelle/site/ISABELLE_html_generator.ML": ("generator", "the ISABELLE pages and data files, from obt/isabelle.obt"),
    "metamath/site/export_Metamath.ML": ("generator", "Metamath site export entry point (tools/export_site.sh)"),
    "metamath/site/Metamath_html_generator.ML": ("generator", "the Metamath pages and data files, from obt/metamath.obt"),
    "nbgt/site/NBGT_html_generator.ML": ("generator", "the NBGT pages and data files"),
    "mktd1/site/MKTD1A_html_generator.ML": ("generator", "MKTD1A pages: loads the mktd1_*.ML files and writes every page"),
    "mktd1/site/mktd1_symbol_words.ML": ("generator", "MKTD1A pages: words that link to a symbol page"),
    "mktd1/site/mktd1_linked_text.ML": ("generator", "MKTD1A pages: coloured text as HTML; the ASCII form of a sign"),
    "mktd1/site/mktd1_tree_printer.ML": ("generator", "MKTD1A pages and book: a syntax tree as Unicode, ASCII and LaTeX with links"),
    "mktd1/site/mktd1_entry_data.ML": ("generator", "MKTD1A pages: index entries as data"),
    "mktd1/site/mktd1_used_by.ML": ("generator", "MKTD1A pages: which lemmas and theorems cite an entry"),
    "mktd1/site/mktd1_entry_rows.ML": ("generator", "MKTD1A pages: one entry as an HTML table"),
    "mktd1/site/mktd1_index_formats.ML": ("generator", "MKTD1A pages: page header, Markdown and JSON index"),
    "mktd1/site/mktd1_symbol_index.ML": ("generator", "MKTD1A pages: registered symbols, symbol index, glossary, decisions"),
    "mktd1/site/mktd1_outline.ML": ("generator", "MKTD1A pages: outline and library theorem pages"),
    "mktd2/site/MKTD2_html_generator.ML": ("generator", "MKTD2 pages"),
    "obt/site/library_rows.ML": ("generator", "the rows of the theory files of texts/ in the notation of MKTD3, for tools/library_outlines.py"),
    "obt/site/mktd3_pages.ML": ("generator", "the MKTD3 pages: the notation of MKTD3 for obt/site/type_theory_pages.ML"),
    "shared/html/class_abbreviations.ML": ("generator", "what the abbreviations of NBGT and BASE say, for the comments of their outlines"),
    "shared/html/defining_axioms.ML": ("generator", "the axioms that define a symbol, for the comment under its row in an outline and for its page"),
    "shared/html/sign_links.ML": ("generator", "which entry each sign of a formula of NBGT, BASE and MKTDS leads to"),
    "shared/html/marked_signs.ML": ("generator", "a printed formula whose signs carry their ASCII form and the entry that explains them"),
    "mktd3/site/formula_signs.ML": ("generator", "a term of MKTD2 or MKTD3 as a list of signs with their Unicode form, ASCII form and link"),
    "mktd3/site/dependent_html_common.ML": ("generator", "rendering of the MKTD2 pages and of the pedestal symbol pages of MKTD3"),
    "mktd3/site/mktd3_symbol_references.ML": ("generator", "MKTD3 declaration and symbol pages; names of record pages"),
    "shared/html/symbol_systems.ML": ("generator", "the system (MKTD1A, MKTD3, both) of each symbol page"),
    "mktd2/mktd2_classification.ML": ("front end", "MKTD2 membership of records and constants (strict pass of the shared pedestal)"),
    "shared/html/html_common.ML": ("generator", "shared escaping and file helpers"),
    "shared/html/used_by.ML": ("generator", "the field Used by of an entry page and the page of the most used entries, for all systems"),
    "shared/html/shared_theorems.ML": ("generator", "which entries of the six systems state the same theorem; the field In Systems"),
    "shared/html/htmltags.ML": ("generator", "the only file that spells HTML tags"),
    "mktd1/site/glossary_page.ML": ("generator", "glossary and design decisions, one page for each part, from docs/reference/glossary.txt and docs/decided/decisions.txt"),
    "mktd1/site/derivation_names.ML": ("generator", "names for the contexts, formulas and terms that occur again in a derivation"),
    "mktd1/site/derivation_reader.ML": ("generator", "reads the data of a derivation and writes its names out"),
    "mktd1/site/derivations.ML": ("generator", "names, addresses and data of the derivations that the site shows"),
    "mktd1/site/symbol_pages.ML": ("generator", "generated/symbols/*.html"),
    "mktd1/site/symbol_ontology_registry.ML": ("generator", "MKTD1A symbol pages: one row for each symbol, the formation rules as trees"),
    "mktd1/site/latex_statements.ML": ("generator", "MKTD1A statements as plain LaTeX, for the book"),
    "site/export_certificates_and_bundles.ML": ("generator", "proof certificates and bundles"),
    "site/certificate_exporter.ML": ("generator", "certificate exporter loader"),
    # loaders and tools
    "all_obelisk_modules.ML": ("tool", "master loader (tools/run_ml_safe.py); compiles the listed modules"),
    "shared/libs/marked_names.ML": ("tool", "marks names of variables written like LaTeX in the text that a printer returns"),
    "shared/libs/libraries.ML": ("tool", "`use` at the beginning of a library: each library is loaded once, and no circles (tools/libraries.py)"),
    "shared/libs/display_name.ML": ("tool", "names of variables written like LaTeX, and how a reader sees them"),
    "mktd1/ansii_parser.ML": ("tool", "ASCII formula parser and formatter"),
    # experiments: kept, not part of the pedestals or the site
    "experiments/lcf.ML": ("experiment", "a separate LCF-style pedestal"),
    "experiments/resolution_prover.ML": ("experiment", "resolution prover"),
    "experiments/tableaux_prover.ML": ("experiment", "tableaux prover"),
    "experiments/tptp_translator.ML": ("experiment", "TPTP exporter"),
    "experiments/unification.ML": ("experiment", "first-order unification"),
    "experiments/subsumption.ML": ("experiment", "clause subsumption"),
    "experiments/mktd1_proof_codes.ML": ("experiment", "D1 of plan 10: time and size of the proof that a theorem is derivable on codes"),
    "experiments/mktd1_closure_list.ML": ("experiment", "step 4.10 of plan 10: DerivesClosure for the list of T, in stored pieces"),
    "experiments/mktd1_loeb_second_list.ML": ("experiment", "GitHub #111: the premise of thm_loeb for one list, the proofs from the list, in stored pieces (mktd1_loeb_second_list.sh)"),
    "experiments/mktd1_closure_inside.ML": ("experiment", "GitHub #111: the helper theorems for the closure of the list, proved inside Provable"),
    "experiments/mktd1_loeb_premise.ML": ("experiment", "GitHub #111: puts the pieces together: thm_loeb_steps_of_the_list, and Löb's theorem for this list"),
    "experiments/mktd1_closure_list_kit.ML": ("experiment", "what the proofs about one list of definitions and axioms share: the list, and the work in stored pieces"),
    "experiments/save_child_quickly.ML": ("experiment", "makes PolyML.SaveState.saveChild fast; to load before it"),
    "experiments/mktd1_proof_codes_axioms.ML": ("experiment", "the definitions and axioms that proofs use, and the class of their codes"),
    "experiments/mktd1_proof_codes_rules.ML": ("experiment", "the lemmas for it, one for each rule and each former"),
    "experiments/mktd1_proof_codes_translation.ML": ("experiment", "the program from a proof in T to the proof for its code"),
    "experiments/hol_definitions.ML": ("experiment", "HOL-style definitional extension"),
}

USE = re.compile(r'(?:CheckSelection\.useIfNeeded|PolyML\.use|\buse)\s*\(?\s*"([^"]+\.ML)"')


# [WHY] The folder says the role (program/README.md); ROLES only adds a description or
# overrides the role of a file in a flat folder (nbgt/, base/).
FOLDER_ROLES = (("/pedestal/", "pedestal"), ("/library/", "library"), ("/tactics/", "library"),
                ("/main/", "tool"), ("/site/", "generator"), ("site/", "generator"),
                ("shared/html/", "generator"), ("shared/libs/", "tool"), ("bridge/", "front end"),
                ("/surface/", "front end"), ("/odl/", "front end"), ("/compiler/", "tool"),
                ("experiments/", "experiment"), ("/examples/", "tool"))


def folder_role(name):
    for part, role in FOLDER_ROLES:
        if ("/" + name).find("/" + part.lstrip("/")) >= 0 if part.startswith("/") else name.startswith(part):
            return role
    return "?"


def strip_comments(s):
    out, depth, i, in_str = [], 0, 0, False
    while i < len(s):
        c = s[i]
        if in_str:
            out.append(c)
            if c == "\\":
                out.append(s[i + 1:i + 2])
                i += 2
                continue
            if c == '"':
                in_str = False
            i += 1
            continue
        if s.startswith("(*", i):
            depth += 1
            i += 2
            continue
        if depth and s.startswith("*)", i):
            depth -= 1
            i += 2
            out.append("" if depth else " ")   # a comment separates words
            continue
        if not depth:
            out.append(c)
            if c == '"':
                in_str = True
        i += 1
    return "".join(out)


@functools.lru_cache(maxsize=None)
def deps(path):
    try:
        text = strip_comments(open(path, errors="replace").read())
    except OSError:
        return []
    names = USE.findall(text)
    # use (mktd3Path "theories" "theory_source.ML")
    names += ["/".join((system, *parts)) for system, *parts in re.findall(r'\((mktd[0-9])Path\s+"([a-z_./]+)"\s+"([A-Za-z0-9_]+\.ML)"\)', text)]
    if path.endswith("all_obelisk_modules.ML"):
        names += re.findall(r'"([^"]+\.ML)"', text)
    # [WHY] A list of bare file names (verified_theorems.ML loads library_*.ML so) names files
    # next to the loader; only names that exist there count.
    names += [n for n in re.findall(r'"([A-Za-z0-9_]+\.ML)"', text)
              if os.path.exists(os.path.join(os.path.dirname(path), n))]
    found = []
    for name in names:
        for base in (os.path.dirname(path), PROG, REPO):
            cand = os.path.normpath(os.path.join(base, name))
            if os.path.exists(cand):
                found.append(cand)
                break
    return found


def closure(roots):
    seen, stack = set(), list(roots)
    while stack:
        f = stack.pop()
        if f not in seen:
            seen.add(f)
            stack += deps(f)
    return seen


def entry_points():
    gate_text = open(os.path.join(REPO, "tools", "verify_pedestals.sh")).read()
    gate = sorted(glob.glob(os.path.join(PROG, "mktd1", "pedestal", "0[0-7]_*.ML")))
    gate += [os.path.join(PROG, n) for n in re.findall(r'use "([a-z_/]+\.ML)"', gate_text)
             if os.path.exists(os.path.join(PROG, n))]
    gate += [os.path.join(REPO, p) for p in
             re.findall(r"((?:tests/sml_slices|tools)/[A-Za-z0-9_/]+\.ML)", gate_text)
             if os.path.exists(os.path.join(REPO, p))]
    roots = {
        "gate": gate,
        "full gate": [os.path.join(PROG, "mktd1", "main", "all.ML")],
        "site export": [os.path.join(PROG, "%s/site/export_%s.ML" % ("mktd1" if s == "MKTD1A" else s.lower(), s))
                        for s in ("NBGT", "MKTDS", "BASE", "MKTD1A", "MKTD1B", "MKTD2", "MKTD3", "ZFCT", "ROCQ", "LEAN3", "LEAN4", "HoTT", "DIHoTT", "AnTT", "HiObTT", "CuAgda", "SimplexTT",
                                  "ISABELLE",
                                  "Metamath")],
        "all_obelisk_modules": [os.path.join(PROG, "all_obelisk_modules.ML")],
        "assistant": [os.path.join(PROG, "bridge", f) for f in ("assistant.ML",)],
    }
    # [WHY] export_certificates_and_bundles.ML reads (not `use`s) the files of its list
    # ordered_unfolded_modules and concatenates them into the SML'97 bundle obelisk_unfolded.ML.
    bundle_src = strip_comments(open(os.path.join(PROG, "site/export_certificates_and_bundles.ML")).read())
    m = re.search(r"ordered_unfolded_modules\s*:\s*string list\s*=\s*\w*\s*\[(.*?)\]", bundle_src, re.S)
    roots["SML bundle (export_certificates_and_bundles.ML)"] = [
        os.path.join(PROG, n) for n in re.findall(r'"([^"]+\.ML)"', m.group(1))
        if os.path.exists(os.path.join(PROG, n))]
    # a file is named by its path from the repository, from program/ or from one of its folders, or by its name alone
    by_name = {}
    for path in glob.glob(os.path.join(PROG, "**", "*.ML"), recursive=True):
        parts = os.path.relpath(path, REPO).split(os.sep)
        for i in range(len(parts)):
            by_name.setdefault("/".join(parts[i:]), []).append(path)
    scripts = [t for folder in ("tests", "tools", "program") for ending in ("py", "sh")
               for t in sorted(glob.glob(os.path.join(REPO, folder, "**", "*." + ending), recursive=True))]
    for t in scripts:
        if os.path.abspath(t) == os.path.abspath(__file__):
            continue
        with open(t, encoding="utf-8", errors="replace") as f:
            names = re.findall(r"""(?:^|['"/ ])((?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.ML)(?=['"\s]|$)""", re.sub(r"(?m)^\s*#.*$", "", f.read()))
        files = [by_name[n][0] for n in names if len(by_name.get(n, [])) == 1]
        if files:
            roots[os.path.relpath(t, REPO)] = files
    return roots


def main():
    tracked = subprocess.run(["git", "-C", REPO, "ls-files", "program/*.ML"],
                             capture_output=True, text=True, check=True).stdout.split()
    files = sorted(os.path.join(REPO, f) for f in tracked
                   if not f.startswith(UNLISTED))
    roots = entry_points()
    reach = {k: (set(v) if k.startswith("SML bundle") else closure(v)) for k, v in roots.items()}
    rows, problems = [], []
    for f in files:
        name = os.path.relpath(f, PROG)
        by = [k for k in roots if f in reach[k] and not k.startswith(("tests/", "tools/", "program/"))]
        for folder, word in (("tools/", "tools"), ("program/", "scripts"), ("tests/", "tests")):
            scripts = [k for k in roots if k.startswith(folder) and f in reach[k]]
            if scripts:
                by.append(", ".join(scripts[:3]) + (" and %d more %s" % (len(scripts) - 3, word) if len(scripts) > 3 else ""))
        role, what = ROLES.get(name, (folder_role(name), ""))
        if role == "experiment" and not name.startswith("experiments/"):
            problems.append(name + ": an experiment outside program/experiments/")
        if role == "?":
            problems.append(name + ": no role in ROLES")
        if not by:
            problems.append(name + ": loaded by nothing")
        rows.append("| `%s` | %s | %s | %s |" % (name, role, what, "; ".join(by) or "nothing"))
    if "--check" in sys.argv:
        print("\n".join(problems) or "OK: %d files, each with a role and a loader" % len(files))
        return 1 if problems else 0
    head = ("# Files in program/: role and what loads them\n\n"
            "Generated by `python3 tools/program_inventory.py` (roles in its `ROLES` table; "
            "do not edit by hand). Roles: **pedestal** (trusted base, FACTBOOK section 13), "
            "**library** (statements and proofs checked when loaded), **front end** (untrusted; "
            "its output is checked by a pedestal), **generator** (writes the site), **tool**, "
            "**experiment** (kept, not part of the pedestals or the site). \"Loaded by\" follows "
            "`use` statements from the gate (`tools/verify_pedestals.sh`), the full gate "
            "(`mktd1/main/all.ML`), the site exports (`export_NBGT.ML`, `export_MKTDS.ML`, `export_BASE.ML`, `export_MKTD1A.ML`, `export_MKTD1B.ML`, `export_MKTD2.ML`, `export_MKTD3.ML`, `export_ZFCT.ML`, `export_ROCQ.ML`, `export_LEAN3.ML`, `export_LEAN4.ML`, `export_HoTT.ML`, `export_DIHoTT.ML`, `export_AnTT.ML`, `export_HiObTT.ML`, `export_CuAgda.ML`, `export_SimplexTT.ML`, `export_ISABELLE.ML`, `export_Metamath.ML`), the master loader "
            "and the scripts of `tests/`, `tools/` and `program/` that name a file; \"SML bundle\" means the file is copied into the single-file "
            "bundle `obelisk_unfolded.ML`. The MKTD1A theory library (`program/mktd1/library/`) is not listed row by row.\n\n"
            "| File | Role | What it is | Loaded by |\n|---|---|---|---|\n")
    with open(OUT, "w") as fh:
        fh.write(head + "\n".join(rows) + "\n")
    print("wrote %s (%d files)" % (os.path.relpath(OUT, REPO), len(files)))
    if problems:
        print("\n".join(problems))
    return 0


if __name__ == "__main__":
    sys.exit(main())
