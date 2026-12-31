# program/mktds/mktds_proof_codes.ML, mktds_selector_proofs.ML, mktds_truth_classes.ML, mktds_explicit_selectors.ML, mktds_tree_programs.ML, mktds_arithmetic.ML, mktds_arithmetic_equations.ML, mktds_arithmetic_bounds.ML, mktds_arithmetic_laws.ML, mktds_arithmetic_divisibility.ML, mktds_arithmetic_sets.ML, mktds_named_sets.ML, mktds_arithmetic_numbers.ML, mktds_substitution_values.ML, mktds_arithmetic_model.ML, mktds_arithmetic_search.ML, mktds_proof_rules.ML, mktds_arithmetic_values.ML, mktds_arithmetic_truth.ML, mktds_arithmetic_formulas.ML, mktds_tree_order.ML, mktds_judgements.ML, mktds_judgement_rules.ML, mktds_tree_proofs.ML, mktds_tree_codes.ML, mktds_rule_formulas.ML, mktds_true_numbers.ML, mktds_proof_formula.ML, mktds_proof_predicate.ML, mktds_diagonal_predicate.ML, mktds_diagonal_lemma.ML, mktds_provability.ML, mktds_theory_towers.ML, mktds_metalemma_verifier.ML

What the theorems mean, and the paper they come from: `docs/explain/SELECTOR_PROOFS.md`. Nothing here is trusted: the
definitions pass `MKTDSPedestal.define`, the theorems are values of `MKTDSPedestal.thm`. The pedestal was not changed for them.
A wrong definition would not make MKTDS unsound, but it would make a theorem say something else, so the choices follow.

## Coded theories

- `[WHY]` A theory is a class d of sets, its axioms, and modus ponens is the only rule. A first-order theory is of this form if
  d contains the generalisations of the logical axioms (Enderton's calculus). So quantifiers need no rule here.
- `[WHY]` Any set may be a formula. A set that is neither `code_bot` nor a `code_imp` is an atom of propositional logic. So the lemmas
  need no premise "a is a formula".
- `code_bot`, `code_imp` and `code_all` are the codes that the pedestal itself gives to ⊥, ⟶ and ∀ (`MKTDSPedestal.statement`); the test
  compares them. `code_neg(a)` is a ⟶ ⊥, not the code of the primitive symbol `Not`.
- `[WHY]` Proofs are sets, by_axiom(a) and by_mp(u, v), and `isProofOf` is a least class. A selector has a proof as its value,
  so "provable" alone (as `Provable` of MKTD1A) is not enough.
- `isProofOf` and `isInstance` demand that their arguments are sets: a pair with a proper class is equal to another pair.

## Selector proofs

- `[WHY]` A verifier is one coded sentence "all x. c", and each c(n) is an instance p(t) of one fixed formula p. A weaker definition, "a
  formula that implies in d, for each n, some formula that says that s(n) proves f(n)", is worthless: d proves each true formula of this kind, so
  ⊥ ⟶ ⊥ would be a verifier of every selector.
- `[WHY]` The names m are a parameter, since different terms name one object: the term s(n) and the numeral of its value.
- `[WHY]` The variable of an open formula has the empty name. Which name is taken does not matter, and one parameter less is needed.
- `hasInstances` demands the instantiation axiom only for the indices, which are the numerals.

## Provability operators

- The map b takes a formula a to the formula "a is provable". In an open formula the variable stays free, as in the usual conditions
  with free variables. The conditions are hypotheses. For PA they are theorems
  (`provability_is_operator`, `mktds_provability_conditions.ML`); for the coded class theory nothing proves them.
- `[WHY]` The last part of `isProofFormula` is the rule for "for some x": from e ⟶ c follows b(a) ⟶ c. It is stated for the two
  sentences c that the proofs use. For each c it would be false: c = e contains the variable.
- `[WHY]` `isProvabilityOperator` speaks of all sets a. For PA the operator speaks of `tree_part(a)`, which is a tree for
  each set a (`provability_is_operator`).

## Explicit selectors

- `[WHY]` w takes the pair (t, a) to the formula "t is a proof of a", with t any set. The open variable is one of the terms, so one formula with the
  variable x says something of all x, as with b.
- `[WHY]` h decides only by formulas "r is a proof of b" and not by any formula: such a term is primitive recursive for these, and for any formula it need not exist.
- `[WHY]` The selector contains a term t for a proof of "⊥ ⟶ x is no proof of ⊥". d proves this formula, so t exists, but the operations do not name it.
  So `consistency_scheme_selected` has t as a variable, and `consistency_scheme_has_selector` says "for some t".

## Primitive recursive functions

- `[WHY]` On trees and not on numbers: proofs are trees here, and with the numbers of trees each step would need a proof in PA. The
  two notions agree, by the numbers of `tree_numbers`: `primitive_recursion_on_numbers` (`mktds_number_programs.ML.dev.md`).
- `[WHY]` Functions are given by programs, and not as sets of pairs: then no set of all trees is needed.
- `[WHY]` "left" and "right" leave a leaf as it is, and recursion treats an input without a second part as a leaf. So each program is total.
- `instances_are_primitive_recursive` needs no recursion: c(n) contains the numeral n itself as a part.

## Examples

The hypotheses about a theory are satisfied together by examples, which are theorems: `selector_proof_example`,
`consistency_example`, `inconsistency_example`, `inconsistency_scheme_example`. They are small models made of truth classes and no arithmetic: they show that the hypotheses do
not contradict each other, not that they hold for PA. In `consistency_example` b(a) is always a provable formula, so d proves b(⊥).

## Peano arithmetic

- `peano_arithmetic` is a least class: it contains the axioms of `scheme_names` and, with a, each "for all y, a". So generalisation
  is no rule of proof, and `arithmetic_generalisation` proves that it holds.
- `[WHY]` The logical axioms and induction speak of all sets, not only of formulas of PA, because `isTheory` and `hasInstances` do. Only names
  and terms are restricted. This proves no new formula of PA (an argument on paper; for trees
  it is the theorem `tree_theory_proves_parts`): read each largest part that is no formula of PA
  as ⊥. That commutes with ⟶, with "for all y" and with the substitution of terms for variables, it keeps "y is not free in a", and so it takes
  axioms to axioms and proofs to proofs.
- `[WHY]` The axioms for S, + and · are given for all terms s and t, not as universal sentences. The sentences follow by `arithmetic_generalisation`.
- The function and predicate signs are the constants that the pedestal would write in such a code; the test compares them.
- `[WHY]` `mktds_arithmetic_equations.ML` has no relation "k is the sum of n and m": that PA proves n + m = k for some numeral k is shown by
  induction, and this is all that the decision of equations needs.
- `[WHY]` `bounded_all(y, z, t, c)` is "for all y and z, y + z = t ⟶ c" and not "for all y, y ≤ t ⟶ c": it needs no quantifier inside the
  premise. Both say the same in PA.
- `peano_arithmetic` is consistent: `arithmetic_is_consistent`, by its standard model, see "The standard model of PA" below.
- `[WHY]` The files about proofs in PA use no class of numbers with its own + and *. The closed terms, up to equality proved by PA, serve as the numbers
  (`mktds_arithmetic_laws.ML`). PA is consistent (`arithmetic_is_consistent`) and refutes each equation between
  different numerals. The file of the model is loaded before all files that need this, so no theorem has the consistency of PA as a premise.
- `calculate hs s t` proves an equation by normal sums of products. `law_at` gives the instance of a law; it takes 1 ms, `rewrite` of
  `mktds_arithmetic_equations.ML`, which builds a proof inside PA, takes much longer.
- `[WHY]` "a is invertible modulo m" is a * x + m * y = m * z + 1. With y, no subtraction is needed, and products of invertible numbers
  are invertible by a calculation; prime numbers and greatest common divisors do not occur.
- `[WHY]` One relation, `tree_numbers`, gives the numbers of names, codes and proofs: all of them are trees, sets built from ∅ and {∅} by
  pairs. The other signs {{∅}} and {{{∅}}} of the pedestal are pairs themselves, (∅, ∅) and ({∅}, {∅}).
- `[WHY]` The number of a pair is (m + n)² + m + 2, not Cantor's (m + n)(m + n + 1)/2 + m, because it is a term of PA.
- Only trees have numbers. The propositional axioms of `peano_arithmetic` are for any sets, so a coded formula can have proofs through formulas
  that are no codes; `proof_names` does not name these proofs.
- `[WHY]` `code_least(y, z, u, r, s, q)` has r twice, as r with the variable y and as s with the variable u. A theorem about two
  substitutions one after the other is then not needed; for given formulas both codes are computed.
- `[WHY]` `numerals_split` says "n + S(z) = y" and not "S(z) + n = y": the cases z = 0 and z = S(z) of "n + z = y" are then "n = y" and this premise, by the axioms for +.
- `[WHY]` `isAuxiliary(z, y, c)` names what each theorem on a bounded quantifier needs of its second variable z; `canBound` and `canSearch` are made of it.
- `[WHY]` The axiom of replacement is "(for all y, c) ⟶ (for all y, c)" ⟶ s = t ⟶ c(s) ⟶ c(t). The premise is provable, so the theory is the
  same. It shows y and c: without it nothing in the axiom bounds the size of c, and a check of proofs in PA could not be a bounded formula.
- Truth (`mktds_arithmetic_truth.ML`): `holds(c, s)` is "PA proves c with the numerals of the environment s put for its variables", and
  `decided(c, s)` is "PA proves or refutes it". `[WHY]` No truth definition with sets: for formulas with bounded quantifiers this one has the
  same laws, because PA is consistent.
- `truth_of` of `mktds_arithmetic_formulas.ML` is an ML function: from a given formula with bounded quantifiers it builds the theorem that
  says when the formula holds. `[WHY]` No induction on all such formulas is needed, because the formula for proofs is one given formula.
- Judgements (`mktds_judgements.ML`): "x is a name", "e is c with t put for x", "u proves a" and others are trees, `says_name(x)` and so on;
  `true_judgements` has the true ones. The list `rules` has 89 rules. Each is sound (`soundness`), and each true judgement comes by one of them
  from judgements with smaller numbers (`by_rules`). `[WHY]` The numbers must get smaller, because the certificate is checked from below;
  the trees `says_...` are padded for this (comment there).
- `code_checked(p)` is the formula "p is below n, and a member of the finite set that a and b name"; the rule formulas use nothing else
  about the certificate. `code_step` is the disjunction of the 89 formulas, and `rules_describe_true_numbers` says what it means.
- The proof predicate (`mktds_proof_formula.ML`): a certificate for x is the number y of a triple (a, b, c); the formula `code_certificate`
  says what a, b and c are, and `code_proof_predicate` is `code_least` of it. `[WHY]` One number y for the three: `code_least` searches one number.
- `[WHY]` `step_is_decided` has no hypothesis about a and b. The search meets numbers y that are no certificates, and PA must refute them.
- `[WHY]` `code_certificate` has its variable as an argument, for the two copies that `code_least` needs. `closing` computes both instances at a
  numeral, and they are the same term, so the pedestal needs no proof that they are equal.
- `least_number` is an ML function: from a proof that a numeral has a property it gives the least one. It is used twice: for the least
  certificate, and to prove by contradiction that a certificate is right about each number up to c.
- `[WHY]` `closing_of` has a table. Without it nested quantifiers take exponential time, as a symbol is closed itself and in its definition.
- `[WHY]` The search of `mktds_tree_order.ML` looks for the way first and proves it afterwards, with a table of answers. Building the theorems
  during the search took minutes for the axioms of PA.
- `[WHY]` Bound names inside these theorems are unusual (`c'`, `p'`): a bound name catches a variable of a code that is put in later, and the
  pedestal then refuses the substitution ("term is not free").

## Fixed points and provability in PA

- A proof in PA of a tree can go through sets that are no trees, and such a proof has no number. `tree_part(c)` is c with each largest part
  that is no tree replaced by one constant (`mktds_tree_proofs.ML`). It takes axioms to axioms, so a tree that PA proves has a proof that is a tree.
- `[WHY]` "x and y are different" is a judgement with rules, not a side condition of the ML function that lists the rules: the third derivability
  condition needs each rule as a formula of PA, with nothing outside.
- `[WHY]` The quotation of a tree is a term built from 0, 1 and the term for pairs, not the numeral of its number. Rules on trees can check it, and the
  quotation of a pair is made from those of its parts.
- `MKTDSJudgementFormula` and `MKTDSJudgementPredicate` are functors: the certificate method gives a formula, and the theorem that PA decides it as it should, for
  each kind of judgement. The instances are the proofs and the diagonal pairs (twice, as `code_least` needs two copies of its formula).
- The diagonal formula says "w is the number of a pair (g, r), r is a quotation of c, and g is c with r put for x". `[WHY]` The pair: the premises of
  a rule must have smaller numbers than its conclusion, so the conclusion shows r. The fixed point then speaks of the number of the pair (g, r), whose first part is g.
- `[WHY]` The variable w gets any numeral, also one that is no number of a tree: the search for the least w tries them all (`number_of_pair_has_parts`).
- `[WHY]` `least_is_equivalent` is an equivalence in PA. `least_is_decided` alone says nothing if PA does not decide q(n), as for the provability formula.
- The second and the third condition, and the fixed points of the operator: `mktds_complete_extensions.ML.dev.md`.
- `provability_of(a)` speaks of `tree_part(a)`. `[WHY]` Then it is a formula for each set a, as `isProvabilityOperator` wants.

## The standard model of PA

`mktds_arithmetic_model.ML` proves `isConsistent(peano_arithmetic)` without hypotheses. The argument on paper above (read what is no formula as ⊥) is not
used: the model gives a truth value to every set.

- `[WHY]` The meaning follows the four kinds of codes (variable, constant, application, binder) and not the grammar of terms and formulas. An
  application is the value of a function, and the signs mean functions. So the substitution lemma and the lemma about names that are not free have one
  case for each kind of code, and hold for all codes, as the axioms of PA demand. A definition by terms and formulas would need more cases: a
  substitution for a variable in the place of a sign, for example.
- A set that is no code means ∅, that is 0 or "false". A formula is true if ∅ is a member of its meaning. So 0 = ∅ and "false" are the same class,
  which does no harm: no formula of PA is used as a number.
- `[WHY]` An argument is cut down to its natural numbers, `number_part`, before a function takes it. The meaning of a junk code can be a proper class, and
  a pair with a proper class is equal to another pair.
- An equation is true if both sides have the same `number_part`. For terms this is equality of their values: `term_value_is_natural`.
- `[WHY]` `recursion` proves one theorem on recursion along the elements of sets, with classes as values, for each step that is given. + and * on omega and the meaning use it here; in other
  files the stages, the values put into codes, `iterate` and `tree_part` use it too. It takes the union of the partial solutions on transitive classes, which needs comprehension for formulas with quantifiers
  over classes. The end of the recursion comes from regularity.
- `[WHY]` Regularity is needed: a set a with a = (a ⟶ ⊥) would be a formula that is true exactly if it is false, and the propositional axioms for
  a prove ⊥.
- `[WHY]` An assignment s is a set of pairs (name, m) with m in the number of this name, not (name, number). So a name without a pair has the number 0, ∅
  is an assignment, and an update is a class of pairs with a formula as its condition.
- `update_twice` and `updates_commute` are equations of sets. So two assignments that agree are equal where this is needed, and no lemma says that the
  meaning depends only on the numbers of the names.
- `sum_value(k, m)` is m + k and `product_value(k, m)` is m · k: the recursion is on k, and its variable is the first argument.

## Towers of theories

- `[WHY]` A theory can be a proper class, so a series of theories is a class of pairs (n, axiom), `extension_tower(d, f)`, and not a function.
- `[WHY]` The added axioms f(n) are arbitrary. In Example 4 f(n) is Con(T_n), a formula that needs the proof predicate of PA.
- `[WHY]` `naturals_have_a_bound` takes the place of the order of the natural numbers: it has a short proof by induction, and is enough
  for `isDirected`.

## The verifier of the metalemmas

- A formula of a coded theory about a code c needs a term that denotes c, its quotation. `name_quotations` and `quotations` relate the
  codes of these terms to the names and codes. `[WHY]` They are relations and not functions, so that no recursion is needed; an induction
  on such a pair gives the parts of the quotation and of the code together.
- `provesCodeRules(d)`: d proves the clauses of the least classes `NotFreeIn` and `FreeForIn` and the facts about bits. `[WHY]` Only for
  quotations, because a class theory proves them only for terms that denote sets.
- That the coded theory MKTDS (`mktds_coded_mktds.ML.dev.md`) proves these formulas is not shown.
- The negation is a ⟶ ⊥ (`code_neg`), as everywhere here. So "x and y are different" is not coded with the symbol `Not` as the pedestal would.
- `[WHY]` `not_free_parts` and `free_for_parts` are needed because the least classes only say how a code gets in, not what its parts are.
- `verified condition` gives the theorem for one condition without metavariables; the test compares its formula with the code by the pedestal.

## Derivations

`derive` takes a term with abstractions, a natural deduction inside d, and eliminates the abstractions by the axioms K and S. `instance_theorem`
proves `isInstance` for given codes; the test compares it with the substitution of the pedestal.
