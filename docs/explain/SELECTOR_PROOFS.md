# Selector proofs in MKTDS

A formalisation of a part of S. Artemov, *Serial Properties, Selector Proofs, and the Provability of Consistency*,
[arXiv:2403.12272](https://arxiv.org/abs/2403.12272), 2024 ("the paper"). One lemma is from E. Gadsby, *Properties of Selector
Proofs*, [arXiv:2509.19373](https://arxiv.org/abs/2509.19373), 2025. The files:

- definitions and proofs: `program/mktds/mktds_proof_codes.ML`, `program/mktds/mktds_selector_proofs.ML`;
- what a selector proof gives, and the theorems of Löb and Gödel, as proofs to be read: `program/mktds/mktds_selector_instances.mktds`,
  `program/mktds/mktds_provability_logic.mktds`;
- Peano arithmetic (PA) as a coded theory: `program/mktds/mktds_arithmetic.ML`;
- the standard model of PA: `program/mktds/mktds_arithmetic_model.ML`;
- the proof predicate of PA: `program/mktds/mktds_proof_predicate.ML`;
- fixed points and provability: `program/mktds/mktds_diagonal_lemma.ML`, `program/mktds/mktds_provability.ML`;
- the consistency results with explicit selectors: `program/mktds/mktds_explicit_consistency.mktds`;
- primitive recursive selectors: `program/mktds/mktds_tree_programs.ML`;
- the usual primitive recursive functions of numbers: `program/mktds/mktds_number_programs.ML`, `program/mktds/mktds_number_functions.ML`;
- the levels Σₙ and Πₙ of formulas: `program/mktds/mktds_formula_levels.ML`, `program/mktds/mktds_quantifier_prefix.ML`;
- truth formulas for these levels (Proposition 1): `program/mktds/mktds_evaluation_formulas.ML`, `program/mktds/mktds_sigma_truth.ML`, `program/mktds/mktds_sigma_truth_in_arithmetic.ML`, and the program for the proofs: `program/mktds/mktds_truth_program.ML`;
- examples 1 and 2: `program/mktds/mktds_complete_induction.ML`, `program/mktds/mktds_induction_selector.ML`, `program/mktds/mktds_inner_induction.ML`, `program/mktds/mktds_polynomial_products.ML`;
- the consistency scheme of PA: `program/mktds/mktds_open_provability.ML`, `program/mktds/mktds_consistency_selector.ML`, `program/mktds/mktds_recursive_selector.ML`;
- the scheme {¬ x:□⊥} of PA: `program/mktds/mktds_inconsistency_scheme.ML`;
- towers of theories: `program/mktds/mktds_theory_towers.ML`, `program/mktds/mktds_consistency_tower.ML`, `program/mktds/mktds_tower_program.ML`;
- MKTDS seen from inside: `program/mktds/mktds_own_consistency.ML`;
- PA with one more axiom: `program/mktds/mktds_arithmetic_extensions.ML`;
- PA with the axioms that a program lists: `program/mktds/mktds_program_runs.ML`, `program/mktds/mktds_listed_provability.ML`, `program/mktds/mktds_listed_consistency.ML`, `program/mktds/mktds_listed_selector.ML`, `program/mktds/mktds_theory_listings.ML`;
- ZF and its extensions: `program/mktds/mktds_set_theory.ML`, `program/mktds/mktds_set_theory_program.ML`;
- the verifier of the metalemmas: `program/mktds/mktds_metalemma_verifier.ML`;
- examples: `program/mktds/mktds_truth_classes.ML`.

The outline of the library, all definitions and theorems: [Selector proofs](https://obeliskproofassistant.github.io/SelectorProofs/outline.html).

A second program, the proof checker of MKTDS written as a theory file, accepts all theorems of the library as it was at commit 7ebed5a4 (1 January 2027, in two runs); what this
says and what has to be trusted: `program/obt/checkers/mktds_checker.obt.dev.md`.

## 1. The idea of the paper

A serial property is a series of sentences F(0), F(1), F(2), ... Write S ⊢ F if S proves F, and, as the paper does, u:F for the formula that says
that u is a proof of F in S, and □F for the formula that says that F is provable in S. There are three ways to say that a theory S proves
the series:

- strongly: S ⊢ ∀x F(x);
- by a selector: there is an operation s with S ⊢ ∀x s(x):F(x);
- instance by instance: S ⊢ F(n) for each n.

The consistency of S is the series ¬ n:⊥, n = 0, 1, 2, ... The second incompleteness theorem says that S does not
prove it strongly. The paper gives a selector proof of it for Peano arithmetic, PA.

## 2. Three levels

1. A **theorem scheme** of MKTDS has metavariables and is a value in the memory of the pedestal. That every instance is a theorem is a fact about the
   pedestal. No theorem of MKTDS says it.
2. A **theorem of MKTDS about codes**, for example: for each set a, `double_negation_proof(a)` is a proof of a ⟶ ¬¬a.
3. A **statement inside a coded theory** d, for example: d ⊢ ∀x s(x):F(x).

A class theory proves the consistency of PA outright. So a selector proof for PA says something only if its verification is carried
out in PA, on level 3. A verification on level 2 is a selector proof in the sense of the paper for a theory at least as strong
as MKTDS.

## 3. Does the scheme of MKTDS correspond to a serial property?

Partly.

- **Yes**: a theorem scheme is a series of sentences, one for each instance, and it need not follow from one sentence. With a metavariable for a formula
  there is no such sentence, because no variable ranges over formulas. Theorem scheme and theorem differ as serial property and universal sentence do.
- **No**: the proof of a scheme is no selector proof. `instantiate` is the selector, but its verification is an argument about the
  pedestal on paper. The paper demands a verification in the theory.
- **Partly**: a metalemma is a proof for *one* instance. The true side conditions are a serial property, and the program
  `MKTDSSideConditions.metalemma` is a selector for it. The theorems `different_names_verified`, `not_free_verified` and `free_for_verified` say
  that a proof exists in each case: a coded theory that proves the few formulas of `provesCodeRules` proves each side condition that holds,
  about the quotations of the names and codes. This is on level 2. That the program finds the proof is tested and not proved.

MKTDS is still the system used here, for another reason: it codes syntax by sets in the theory itself, without quotation, so proofs can be sets and
a selector can have them as values. In MKTD1A, `Provable(D, p)` says that a sequent is in a least class, and there is no code of a derivation. For
results on PA itself, or on the theory itself, MKTD1A is ahead: it has the codes of its own axioms and rules.

The two levels side by side: the theorem scheme `double_negation_intro` is P ⟶ ¬¬P on level 1. The theorem `double_negation_selected`
is the same series on level 2, with an explicit selector (Example 3 of the paper).

## 4. Table

d is a coded theory: a class of axioms that contains propositional logic, with modus ponens.

| Paper | Here | Difference |
|---|---|---|
| series {F(0), F(1), ...}, Section 1.2 | a class f with a set `value(f, n)` for each n in i, `isSeries` | f and i are any classes; the paper has primitive recursive series |
| u:F, proof predicate | `isProofOf(u, a, d)` | proofs are trees, not numbers |
| selector (i), Section 1.3 | `isSelector(s, f, i, d)` | s is any class; the paper demands a primitive recursive term: `isPrimitiveRecursive(s, i)`, below |
| the formula u:F inside the theory | `isProofPredicate(p, m, d)` | hypothesis: d decides p correctly; for PA the theorem `proof_predicate_of_arithmetic`. `isProofNotion(p, m, i, d)` joins it with the other two hypotheses about d |
| selector proof ⟨s, v⟩, Section 1.3, Definition 1 | `isSelectorProof(s, u, f, i, p, m, d)` | the verified sentence is ∀x c, with c(n) = p(t), t a name of the pair of s(n) and f(n) |
| Example 3, X ⟶ ¬¬X | `double_negation_selected`; in PA `double_negation_selected_in_arithmetic`, `double_negation_term_is_right`, `double_negation_selector_is_primitive_recursive` | in PA s is a term, and x is any tree; "x is the number of a tree" is a premise, which cannot be left out: `double_negation_selected_only_for_trees`. The paper assumes that each number is a code |
| Example 4, the union of PA, PA + Con(PA), ... | `proof_in_directed_union`, `proof_in_tower`, `tower_is_consistent` | for any theory d and any added axioms f(0), f(1), ... |
| the same for the consistency statements of PA | `proof_from_union`, `stage_proves_consistency_before`, `union_is_consistent` | no hypotheses; Con(PA_n) is "PA does not prove A(n) ⟶ ⊥", A(n) the conjunction of the axioms added before |
| Example 4, the union proves its own consistency scheme, and not its consistency as one formula | `union_has_listing`, `union_proves_consistency_scheme`, `union_does_not_prove_consistency` | no hypotheses; "a proof in the union" is a proof from the axioms that a program lists, for any program p that lists those of the union |
| Definition 2, "strongly provable" | `Proves(d, e)`, e an open formula | an open formula stands for its closure |
| Definition 2, "provable" | `Proves(d, value(b, e))`: d proves that e(x) is provable, form (6) of the paper | in Section 5.2 and below; weaker than a selector in general |
| Proposition 2(i), a strong proof gives a selector | `strong_proof_gives_selector` | explicit selector, for any theory d; verified in MKTDS |
| the same for PA, with a primitive recursive selector | `strong_proof_gives_primitive_recursive_selector` | the function is on trees; on numbers it is the same notion (`primitive_recursion_on_numbers`); verified in MKTDS |
| the same, verified in PA | `strong_proof_gives_selector_in_arithmetic`, `strongly_provable_scheme_has_selector`, `strong_selector_is_primitive_recursive` | no hypotheses; F at the numeral q is written "for all n, if n = q, F"; PA has no term for the numeral of x, so s is described by a formula |
| Section 3, the selector by partial truth definitions, ∀x[s(x):(¬ x:⊥)] in PA | `uniform_selector_exists`, `uniform_selector_is_primitive_recursive` | no hypotheses; one program s; the way differs in some steps: section 7, step 13 |
| the convention of the paper that each primitive recursive function is a term | `programs_are_total_in_arithmetic` | PA proves that each program has exactly one result for each tree |
| PA | `peano_arithmetic`: `arithmetic_is_theory`, `arithmetic_has_instances`, `arithmetic_decides_equations`, `finite_sets_have_names`, `arithmetic_is_consistent` | consistency is proved in MKTDS by the standard model, not in PA; its proof predicate: section 7 |
| Proposition 2(i), for the map b | the condition "if d proves a, it proves b(a)" in `isProvabilityOperator` | a hypothesis about d; for PA the theorem `provability_is_operator` |
| Proposition 2(ii), Corollary 2 | `selector_gives_instances` | without the assumption that d is consistent |
| its proof: s(n) is a proof of F(n) | `consistent_selector_is_right` | d consistent is a hypothesis; for PA `arithmetic_selector_is_right`, without hypotheses |
| Corollary 1 | `no_selector_for_falsity` | d consistent is a hypothesis; for PA `no_arithmetic_selector_for_falsity`, without hypotheses |
| second incompleteness theorem | `loeb`, `consistency_unprovable` | from the conditions of Hilbert, Bernays and Löb and fixed points, which are hypotheses about d: `isProvabilityNotion(b, d)` |
| the same for a theory t over d | `generated_consistency_unprovable` | t proves c just if d proves k → c for some k in a class, as the conjunctions of its axioms; one proof by Löb's theorem, used for ZF and for listed axioms |
| the same for PA | `provability_of_arithmetic`, `loeb_for_arithmetic`, `arithmetic_does_not_prove_consistency` | no hypotheses |
| Section 5.2, the scheme {¬ x:⊥} | `consistency_scheme_provable` | in the form (6) |
| the same in the form (7), s(x):(¬ x:⊥) | `consistency_scheme_selected`, `consistency_scheme_has_selector` | explicit selector; hypothesis: d has the terms of `hasSelectorTerms` |
| both forms for PA, by its own proof predicate | `consistency_scheme_provable_in_arithmetic`, `consistency_selector_is_total`, `selector_gives_least_proofs`, `selector_is_primitive_recursive` | no hypotheses; the selector is a formula of PA, "the least proof", and the function that it describes is primitive recursive |
| ... as a selector proof ⟨s, v⟩ | `consistency_scheme_has_selector_proof` | hypothesis: s(n) and f(n) are what the selector and the scheme name at n (`isVerifier`) |
| (7) gives (6), Section 4 | `explicit_gives_provable` | hypothesis: d proves b(a) from t:a |
| {¬ x:□⊥} has no selector | `inconsistency_scheme_has_no_selector` | no term at all, primitive recursive or not |
| Proposition 3, the scheme is not strongly provable | `consistency_scheme_not_strongly_provable` | the same hypotheses, d consistent |
| the same for PA | `consistency_scheme_not_strongly_provable_in_arithmetic` | no hypotheses |
| Section 4.1, an extension T of PA proves its own consistency scheme | `consistency_scheme_of_extension`, `extension_does_not_prove_consistency` | for T = PA with one axiom a that is a tree (so also with finitely many); the second theorem assumes that T is consistent; "u is a proof of c in T" is expressed by u:(a ⟶ c) in PA |
| Section 4.1, the same for T = PA with infinitely many axioms | `listed_theory_proves_consistency_scheme`, `listed_theory_does_not_prove_consistency`, `proofs_of_listed_theory`, `listed_selector_gives_least_proofs`, `listed_selector_is_primitive_recursive` | a primitive recursive program lists the axioms, which are trees; the second theorem assumes that T is consistent (`program/mktds/mktds_program_runs.ML.dev.md`) |
| Section 4.1, the same for ZF | `set_theory_proves_consistency_scheme`, `set_theory_does_not_prove_consistency` | both for each program that lists the axioms, and there is one (`set_theory_has_listing`); hypothesis of the second: `set_theory` is consistent; for `set_theory`, ZF with a quantifier for numbers (`program/mktds/mktds_set_theory.ML.dev.md`); see section 6 |
| Section 4.1, the same for the extensions of ZF | `set_theory_has_listing`, `set_theory_extensions_have_listings`, `set_theory_extensions_prove_consistency_scheme`, `set_theory_extensions_do_not_prove_consistency` | for `set_theory` with the axioms that a primitive recursive program lists, which are trees; the last theorem assumes that the extension is consistent |
| Section 4.1, the same for every class d of axioms that a program lists | `listing_proves_consistency_scheme`, `listing_does_not_prove_consistency`, `proofs_of_listing` | d contains PA; "a proof in d" is a proof from the axioms that the program lists |
| the same for a theory d | `own_consistency_scheme`, `operator_with_axiom`, `fixed_points_with_axiom` | hypothesis: d recognises its proofs of a ⟶ ⊥ |
| the same for MKTDS seen from inside | `coded_mktds`, `own_consistency_instances`, `own_scheme_provable`, `own_scheme_not_strongly_provable` | the scheme is stated; that it is provable has the hypotheses of `consistency_scheme_provable`: section 6 |
| Section 4 and Proposition 3, {¬ x:□⊥} is not provable (Kurahashi, Sinclaire) | `unprovability_of_inconsistency_not_provable` | hypothesis: d does not prove □⊥ |
| {¬ x:□⊥} is instance provable | `unprovable_is_instance_provable` | for any proof predicate p |
| Proposition 3(i), both halves | `inconsistency_scheme_only_instances` | one formula p for the scheme and its instances; hypothesis: d does not prove □⊥ |
| the same for PA | `inconsistency_scheme_only_instances_in_arithmetic`, `falsity_is_not_provable` | no hypotheses |
| Gadsby, Proposition 4.1 | `boxed_only_if`, `boxed_if` | one formula at a time |

### Each numbered statement and example of the paper

This table says for each of them what is proved and how it differs from the paper. "In work" means that no theorem of the main branch says it yet. The table above has the
details and the text between the numbered statements. Whoever proves more changes the row in the same pull request.

| Paper | State | Theorems | Difference |
|---|---|---|---|
| Example 1, complete induction | proved in MKTDS and in PA | `arithmetic_proves_complete_induction`, `complete_induction_selector_is_right`, `each_formula_has_instance`; in PA `induction_selected_in_arithmetic`, `arithmetic_verifies_induction_selector`, `arithmetic_proves_induction_for_code_numbers`, `code_numbers_have_conditions` | an instance is a triple: the formula p, a second variable y, and p with y for x. The selector is a term s(y, p, e). PA proves for each number p of a code that such y and e exist and that s(y, p, e) is a proof; no term of PA computes y and e from p |
| Example 2, products of polynomials | proved in MKTDS and in PA | `product_is_polynomial`, `product_selector_is_primitive_recursive`; in PA `polynomial_products_in_arithmetic`, `product_selector_verified_in_arithmetic`, `recognised_terms_are_polynomials` | in PA the selector is a formula for the least pair of a product and its proof. That the primitive recursive selector is right is proved in MKTDS, not in PA |
| Example 3, X ⟶ ¬¬X | proved in MKTDS and in PA | `double_negation_selected`; in PA `double_negation_selected_in_arithmetic`, `double_negation_term_is_right`, `double_negation_selector_is_primitive_recursive` | in PA "x is the number of a tree" is a premise, which cannot be left out: `double_negation_selected_only_for_trees`. The paper assumes that each number is a code |
| Example 4, the union of PA, PA + Con(PA), ... | proved | `union_is_consistent`, `union_proves_consistency_scheme`, `union_does_not_prove_consistency` | a proof in the union is a proof from the axioms that a program lists |
| Proposition 1, truth definitions | proved | `sigma_truth_has_level`, `pi_truth_has_level`, `truth_is_correct`, `falsity_is_not_true`, `lists_cover_formulas` | none in the statement; also for Πₙ. The variable of the truth formula itself must not be free in the formula φ |
| Remark after Proposition 1, the proofs are primitive recursive in n and φ | proved | `program_for_sigma`, `program_for_pi` | one program for Σₙ and one for Πₙ. Each gets the numeral of n and a code of φ, and computes the list of the variables of φ too. The variable of the truth formula must not occur in φ, not even bound. Notes: [`mktds_truth_program.ML.dev.md`](../../program/mktds/mktds_truth_program.ML.dev.md) |
| Section 3, PA proves the consistency of PA by a selector | proved in PA | `uniform_selector_exists`, `uniform_selector_is_primitive_recursive` | PA verifies one primitive recursive selector for all x at once, by partial truth definitions. The level of a truth definition is a number, and the formulas in x are shown to be true one after another, not by Proposition 1 for their conjunction: section 7, step 13. Another selector, the least proof: `consistency_selector_is_total` |
| Section 4, PA has no selector proof for the consistency of PA + Con(PA) | proved for the scheme {¬ x:□⊥} | `inconsistency_scheme_only_instances_in_arithmetic` | this is formula (12) of the paper, not the step that leads to it |
| Section 4.1, extensions of PA | proved for each class of axioms that a program lists | `listed_theory_proves_consistency_scheme`, `listed_theory_does_not_prove_consistency` | the paper allows any theory T that contains PA; without a list of its axioms PA has no formula "u is a proof in T" |
| Section 4.1, ZF | proved | `set_theory_proves_consistency_scheme` | for ZF with a quantifier for numbers; ZF with ∈ only is in work |
| Definition 1, a scheme and its proof | defined | `isSelectorProof`, `isPrimitiveRecursive` | the selector is a class or a formula, since PA has no term for it |
| Definition 2, three kinds of provability | defined | `isSelectorProof`, `Proves` | "strongly provable" and "instance provable" are written with `Proves` |
| Proposition 2 (i), strongly provable gives provable | proved in PA | `strong_proof_gives_selector_in_arithmetic`, `strongly_provable_scheme_has_selector`, `strong_selector_is_primitive_recursive` | s is described by a formula, since PA has no term for the numeral of x; F at a numeral q is written "for all n, if n = q, F" |
| Proposition 2 (ii), provable gives instance provable | proved | `selector_gives_instances` | none; consistency is not needed |
| Corollary 1, no serial property with ⊥ | proved | `no_selector_for_falsity`, `arithmetic_is_consistent` | none; that PA is consistent is a theorem of MKTDS, not of PA |
| Corollary 2, no new theorems | proved | `selector_gives_instances` | none |
| Proposition 3 (i), instance provable does not give provable | proved for PA | `inconsistency_scheme_only_instances_in_arithmetic` | none; the paper proves it as part (ii) |
| Proposition 3 (ii), provable does not give strongly provable | proved for PA | `consistency_scheme_provable_in_arithmetic`, `consistency_scheme_not_strongly_provable_in_arithmetic` | none; the paper proves it as part (i) |
| Section 5.2, the short selector | proved | `consistency_scheme_selected`, `consistency_scheme_provable_in_arithmetic` | the first for a theory with terms for proofs, the second for PA |

Each set of hypotheses about an arbitrary d can be satisfied (for the theory `extended_mktds` of the row "seen from inside" this is open): `selector_proof_example`, `consistency_example`, `inconsistency_example`,
`inconsistency_scheme_example`, `consistency_selector_example`, `no_selector_example`, `consistent_theory_proves_rules`. These are small
models, not PA.

### Explicit selectors

In the form (7) the theory d has terms for proofs: `value(w, (t, a))` is its formula t:a. `hasSelectorTerms(w, k, q, h, d)` says
what the short proof of Section 5.2 needs: d is a theory, each theorem of d has a term, k applies a proof of an implication, q(x, a) proves ¬ x:a if x is no proof of a, and h decides between two terms by the question whether r is a proof of b. The selector is `consistency_selector`: if x is a proof of ⊥, apply a proof of
⊥ ⟶ ¬ x:⊥ to x, else q(x, ⊥).

PA has only the terms of 0, S, + and ·, and the number of digits of the number of the numeral n, as a code, grows exponentially with n. So for PA the selector is a formula and not a
term: section 7, steps 10 and 11. That the formula `isProofFormula(e, a, b, d)` fits PA needs a map b that puts the numeral of the free variable into the formula:
`open_provability`, and not `arithmetic_provability`, where b(e) says that the closure of e is provable.

A primitive recursive function is given by a program on trees (`tree_programs`). Each program has exactly one result for each tree:
`programs_have_one_result`, `programs_are_total`. This is the usual notion: a program on trees is a primitive recursive function on the numbers of the
trees (`tree_programs_are_number_programs`), and for a function from numerals to numerals both notions are the same (`primitive_recursion_on_numbers`). The usual
functions are `number_programs`: 0, S, projections, composition and primitive recursion. So the selector for the consistency of PA is primitive recursive in the usual sense:
`selector_is_number_recursive`.

## 5. Remarks on the paper

- The proof of Proposition 3 has its two parts in the wrong order: part (i) of the proof shows statement (ii), and part (ii) shows statement (i).
- Proposition 2(ii) holds without any assumption of consistency: if S is inconsistent, it proves F(n) anyway. The printed proof refers to
  the consistency of PA. It is needed for the stronger claim that s(n) *is* a proof of F(n).
- Corollary 1, "PA does not prove serial properties containing ⊥", does need that PA is consistent. The proof of Proposition 2(ii) says that a contradiction in PA
  "was proved to be impossible earlier". What was proved earlier is the selector proof of the scheme, and that does not yield
  this: an inconsistent theory has a selector proof of every serial property. The consistency of PA is an assumption here.
- That (13), □□⊥ ⟶ □⊥, is not provable in PA is called easy. By Löb's theorem it needs exactly that PA does not prove □⊥, that is, that
  PA + Con(PA) is consistent. This is more than the consistency of PA, and it is an explicit hypothesis here.
- `consistency_scheme_provable` formalises the short proof of Section 5.2, and `uniform_selector_exists` the one of Section 3 by partial truth definitions. The paper says that the
  short one is a proof of the scheme but no "contentual" proof of consistency. The definitions of the paper, and those here, do not
  separate the two: the difference is not a formal one.

## 6. What is not formalised

What the table in section 4 calls "in work". Fixed points of `open_provability`, which no result here needs.

ZF in the language with ∈ only: `set_theory` has names for numbers and a quantifier for them besides. That it proves nothing new about sets is not shown. ZF has no signs 0, S, + and ·, so there
"ZF proves its own consistency scheme" speaks of a translation of the formulas of PA. For the scheme one would have to show that ZF proves the translation of each theorem of PA, with + and ·
defined by recursion on ω. The paper gives no such statement: it says that the methods "seem to apply" to ZF (Section 4.1).

MKTDS as a coded theory: that a formula of it says "is provable in MKTDS" and satisfies the conditions of Hilbert, Bernays and Löb, as
`provability_is_operator` shows for PA. Its axioms, rules and consistency scheme are there (`program/mktds/mktds_coded_mktds.ML.dev.md`).

## 7. The way to the proof predicate of PA

`isProofPredicate(p, m, d)` does not say how m gives names to pairs of a proof and a formula. So a poor choice of m makes it easy: let the even
numerals name the pairs (u, a) where u is a proof of a, and the odd ones the other pairs; then "x is even" is a proof predicate. (An
argument on paper.) The paper means the usual numbering, so m has to be fixed first, by a definition that follows the way proofs are built.

1. PA decides each equation between closed terms: done, `arithmetic_decides_equations`.
2. PA decides each closed formula whose quantifiers are bounded by terms. Done for each given formula: one theorem
   for each connective and quantifier, such as `bounded_some_is_decided`.
3. Numbers for formulas and proofs.
   - A finite set of numbers is named by two numbers, by Gödel's method with divisibility: done, `finite_sets_have_names`.
   - Codes and proofs are trees, built from two sets by pairs, and each tree has a number: done, `trees_have_numbers`, `number_is_unique`. The
     relation m is `proof_names`: the name of (u, a) is the number of this pair.
4. A formula p that is true of a number exactly if it is the number of a proof and of its last formula.
   - A *judgement* is a statement such as "x is not free in c", "e is the result of that substitution", "u is a proof of a", written as a
     tree. 85 rules give exactly the true ones, each from judgements with smaller numbers: done, in `mktds_judgements.ML` and
     `mktds_judgement_rules.ML`.
   - A *certificate* for a number n is a finite set of numbers up to n: each of them is in the set exactly if a rule gives it from smaller
     members. So one certificate answers yes or no. One formula of PA with bounded quantifiers says "a rule gives n from smaller members":
     done, `rules_describe_true_numbers`.
   - A certificate can be much larger than n, so the quantifier over certificates has no bound by a term. The formula p says "the least
     certificate for n has n as a member". PA decides such a formula: `least_is_decided`. The formula is `code_proof_predicate`.
5. `isProofPredicate(p, m, peano_arithmetic)`: done, `proof_predicate_of_arithmetic`, without hypotheses. Each number has a certificate, by
   `finite_sets_have_names`. Each certificate is right, by induction on the numbers up to n. The instance of p at a numeral is one code:
   `substitution_is_unique`.
6. The first derivability condition: done, `theorems_are_provable`. If PA proves a, it proves `provability_of(a)`, the formula "a is provable".
7. Fixed points: done, `fixed_points_exist`. The same method as in step 4 gives a formula for "w is the number of a diagonal pair of the formula with the number x".
8. The second and the third condition are statements about all numbers inside PA, also for certificates that no numeral names. Done:
   `second_derivability_condition`, `third_derivability_condition`. No proof in PA is written down. By a completeness theorem,
   `in_complete_extensions_is_provable`, it is enough to show that the formula is in each complete extension of PA, and the numbers of such an extension are a model of
   PA in which MKTDS can reason. The third condition is an induction along the 85 rules there: PA proves each rule as a formula, so from
   "PA proves the premises" follows "PA proves the conclusion".
9. All conditions together: `provability_is_operator`, `operator_has_fixed_points`.
10. The consistency scheme. The third condition speaks of true statements "x is a proof of a". The scheme needs the same for the others: if x is no proof of a, PA proves
   so for the numeral of x. This is an induction along the numbers in the same way, where PA refutes each step of a rule that would lead to x. Then the
   formula n:⊥ satisfies `isProofFormula`: `falsity_proof_formula`. So PA proves that for each n the formula ¬ n:⊥ is provable:
   `consistency_scheme_provable_in_arithmetic`. The selector takes the least proof: `consistency_selector_is_total`.
11. The selector is primitive recursive: done, `selector_is_primitive_recursive`. A least number need not be primitive recursive in general; here a bound is known. A
   program decides in PA, number after number, which numbers are the numbers of true judgements, and gives the proofs. If n is no proof of ⊥, it thus gets a proof in PA of this fact,
   and from the tree of this proof a bound for its number. If n is a proof of ⊥, each formula has a proof that is a term in n. Below the bound it searches. PA proves
   for each n that the result is the least proof: `selector_gives_least_proofs`.

12. Truth definitions, the method of Section 3 of the paper: for each n a formula Trₙ of PA says which formulas of level n are true. There are two.
   - `sigma_truth(n)`, for the levels Σₙ of the paper and formulas with free variables: its own level is Σₙ₊₁ (`sigma_truth_has_level`), and PA proves Trₙ(φ, y) ⟷ φ for each Σₙ formula φ and
     the list y of its variables, and ¬Trₙ(⊥): done, `truth_is_correct` and `falsity_is_not_true`. This is Proposition 1. A bounded formula is evaluated by a finite set of values;
     each block of quantifiers is one move of a game, so n moves are enough (`program/mktds/mktds_formula_levels.ML.dev.md`).
   - `truth_definition(n)`, where the level bounds the depth of a formula, for sentences: done, `truth_definition_is_correct` and `falsity_is_never_true`. From a proof u of a sentence PA thus
     gets a proof that u proves only what is true, and not ⊥: done, `what_a_proof_proves_is_true` and `truth_excludes_falsity`. For all u at once: step 13.
13. The selector of Section 3 as one function, verified in PA for all x at once: done, `uniform_selector_exists`. From x a program makes a formula Tₓ of truth and a proof in PA that Tₓ meets
   Tarski's conditions for each formula with a number at most x. Each formula in a proof has a smaller number than the proof. So PA proves for each x, by induction along x as a
   proof, that x proves only what Tₓ calls true, and not ⊥. Where this differs from the paper:
   - The level is a number and not a quantifier depth, so nothing about depths is needed inside PA, and x may be any number, also one that is no proof.
   - The paper takes the conjunction of all formulas in the proof, proves it and turns it into its truth by Proposition 1. Here PA proves by induction along the proof that
     each formula in it is true.
   - PA proves the steps "from T for x to T for x + 1" and "T for x gives ¬ x:⊥" only once, for a letter in the place of T (`invariant_goes_up_in_arithmetic`, `invariant_ends_in_arithmetic`). The
     program puts each formula for the letter in these fixed proofs, and PA proves that the results are proofs. Notes: `program/mktds/mktds_invariant_statements.ML.dev.md`.

So the consistency scheme of PA is provable in PA instance by instance: `consistency_instances_provable`.
