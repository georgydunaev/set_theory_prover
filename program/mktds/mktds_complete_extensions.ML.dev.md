# program/mktds/mktds_fresh_names.ML, mktds_complete_extensions.ML, mktds_extension_*.ML, mktds_refuted_steps.ML, mktds_provability_conditions.ML, mktds_open_provability.ML, mktds_consistency_selector.ML, mktds_inconsistency_scheme.ML

The second and the third condition of Hilbert, Bernays and Löb for the formula `provability_of(a)` of `mktds_provability.ML`, the fixed points of the
operator, and the theorems of Löb and Gödel for PA. Everything before it: `mktds_selector_proofs.ML.dev.md`. The idea: `docs/explain/SELECTOR_PROOFS.md`,
section 7, step 8.

## Why complete extensions

- `[WHY]` No proof inside PA is written. The usual way gives a derivation in PA for each fact about sequences, substitutions and proofs. Here a
  complete extension h of PA is taken (`isCompleteExtension(h)`), its closed terms are made to points, and MKTDS reasons about the points with its own
  quantifiers and its own equality. `in_complete_extensions_is_provable` turns the result into a theorem of PA. This is the completeness theorem for PA, not
  for all theories.
- `[WHY]` The witnesses are parameters: free variables with names from an infinite class that no formula of these files uses (`mktds_fresh_names.ML`). PA
  has no constants to spare, and a new constant would be a new language.
- A theorem about an extension has the hypothesis `isCompleteExtension(h)`. That PA is consistent is a theorem, by the standard model.

## Points and what formulas say

- `[WHY]` `point_of(h, t)` is one parameter for all terms that h makes equal, by global choice. So equality of points is "=", and equations can be used for
  rewriting.
- `reading` gives for a formula c the statement about points that is equivalent to "c is in h". Definitions stay closed: `add_point_symbol` makes for each
  symbol f of terms a symbol `point_f`, at the first use. `[WHY]` Opened, a rule has thousands of symbols.
- So for a symbol f of trees, `number_f` is its term in PA, `point_f` the point of this term, and `point_number_f` belongs to the code of the term. If q is a
  quotation of n, `point_number_f(q)` is a quotation of `point_f(n)`.
- The variables r, r' and r'' (`closed_variables`) stand for closed terms in a formula, such as quotations of given trees. The theorem is instantiated afterwards.
- `isAssignmentInto(k, s)`: s gives to names members of the class k, or nothing. The same theorems serve for codes and for points of h.
- `codes_without_values`: values for names that are not free in c do not change c. Closed terms and sentences are cases of this.
- A closed term may be put for a variable if it `fits`. For a point and for a parameter this is so, because no formula uses a parameter.
- Lemmas about symbols (`value_lemmas`, `tree_lemmas`, `put_lemmas`, `quote_lemmas`) are made once for each symbol. `[WHY]` Without them the time for a
  nested term grows with the square of its size, or worse: put_absent took 27 s and takes 0.3 s.

## Finite sets of points

- `sets_by` is comprehension: for each formula c and point w some a and b name the set of the points up to w for which c holds. All other sets come from it:
  certificates, the sets of numerals, assignments. `[WHY]` It is an induction inside h on the bound, so c must be a formula of PA and not any property of points.
- `correct_sets_exist` (certificates): if a set is correct for the numbers less than n, the set of all numbers up to n to which a rule leads from it is
  correct up to n (`next_correct`). `[WHY]` So no set is made by adding one number, and no case "n is in the set or not" is needed.

## True numbers

- `isTrueIn(h, n)`: some certificate has n as a member. `rules_reach`, `rules_lead`: n is true exactly if a rule leads to it from smaller true
  numbers. All proofs by induction use only this (`by_rules`, `rule_induction`), not certificates.
- The rules carry conditions on sizes ("t is at most e"). `[WHY]` `detachment` and `instance` are the rules for proofs and for "for all" without
  these conditions: a proof is at least as large as its formula, and a term that is larger than the result was not used, so 0 does as well.

## The third condition

- T(n) is the formula "n is a true number". A number n is *reflected* if T is provable for each quotation of n (`isReflectedIn`).
- `rule_in_arithmetic`: PA proves each rule, "for all v0, ...: T(premise) ⟶ ... ⟶ T(conclusion)", by completeness. `rule_reflects`: so in h the rule
  leads from reflected numbers to a reflected number; the quotations of v0, ... are put for the variables one after another. The substitutions are true
  judgements in h, so they are proved by the rules for substitutions.
- `[WHY]` `code_for_term(T, t)` is "for all n, if n = t, T(n)" and not T with t put for n: the term t then occurs once and T is never opened.
- `true_is_reflected`: each true number is reflected, by induction along all 89 rules. With "f is a proof of a" for n this is the third condition.
- For numbers that are not true see the next section.

## Numbers that are not true

`untrue_is_refuted`: if n is not true in h, then "¬T(numeral of n)" is provable in h. With "x is a proof of ⊥" for n: if x is no proof of ⊥, PA proves so for the
numeral of x. The way, one file for each step:

- `[WHY]` Numerals and not quotations name the numbers here. A quotation follows the parts of a tree, and a number that is not true need not be a
  tree. `numeral(q, x)` is a formula of PA with a finite set of pairs as witness. Each point has one numeral (`numerals_exist`, `numeral_is_unique`), also a
  number that no numeral of PA names.
- A closed term t is a *name* of x if PA proves that t is equal to the numeral of x (`isNamedIn`). `name_by` finds this for each symbol. A quotation is a name too
  (`quotation_is_named`), so the results for quotations and for numerals can be used together (`change_lemma`).
- PA refutes each single step of a rule: the numbers u1, ..., u6 of a step are numerals, and either they do not have the form of the rule, which PA
  decides (`mktds_extension_tuples.ML`), or some premise is not true, and is refuted by the hypothesis of the induction.
- `[WHY]` One search and not six: the variables of a step are one tuple below a bound, so one induction inside h on the bound is enough.
- `[WHY]` `put_with` gives the points of the parts together with the substitution, and `one_variable_atom` reads a formula once for all environments. Without them
  these files took minutes, now seconds.

## Formulas with a free variable

- `open_provability` takes a to "a is provable at the numeral of n". The free variable is n_, the variable of `code_for_term(a, t)`, "for all n, if n = t, a".
  `[WHY]` So a is not opened and may be any set, as `isProvabilityOperator` wants. Its three conditions are proved for trees and closed terms r
  first (`necessitation_at_numerals`, `detachment_at_numerals`, `reflection_at_numerals`).
- `isProofFormula(e, a, open_provability, peano_arithmetic)` holds for a = ⊥ and a = "⊥ is provable". The last condition of the definition needs: if a is provable at one
  numeral, a is provable. That holds for these two, because no value of n_ matters, and not for each a.
- `[WHY]` The selector is a formula: PA has no term for it. `code_least_proof(r, y)` says that y is the least proof of the formula with the number r at the numeral of n_.
  `consistency_selector_is_total`: PA proves that for each n_ there is exactly one such y. That the function is primitive recursive: `mktds_decision_programs.ML.dev.md`.
- The fixed points of `open_provability` are not proved. `consistency_scheme_not_strongly_provable_in_arithmetic` does not need them.

## The scheme that has only instances

`mktds_inconsistency_scheme.ML`: PA does not prove "for each n: 'n is no proof of □⊥' is provable", with □⊥ for "falsity is provable", but it proves each instance.

- `[WHY]` Without the fixed points of `open_provability`, which are not proved. From the scheme follows □□⊥ ⟶ □⊥ with the closed formulas of `provability_of`, since no value of n_
  matters in "falsity is provable at the numeral of n_" (`falsity_everywhere`). `loeb_for_arithmetic` then gives a proof of □⊥, and `true_provability_is_proved` one of ⊥.
- The instances are for every numeral n, also for one that is the number of no tree. `[WHY]` The program `numbers_are_decided` gives a proof in PA that n is a proof of a, or that it is none,
  and in the first case PA proves "a is provable", so also a.

## Fixed points

- `provability_has_fixed_points` is about all sets a, as `hasFixedPoints` wants. `[WHY]` The diagonal lemma speaks of codes only. It is used for the formula
  "w is the number of a pair (y, u), and (y ⟶ a) is not provable", which contains the quotation of `tree_part(a)` and not a. This gives a code g with
  g ⟷ "(g ⟶ a) is provable", and g ⟶ a is the fixed point.
