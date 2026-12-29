# program/mktds/mktds_fresh_names.ML, mktds_complete_extensions.ML, mktds_extension_*.ML, mktds_provability_conditions.ML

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
- A theorem about an extension has the hypotheses `isCompleteExtension(h)` and `isConsistent(peano_arithmetic)`. `given_consistency` removes the second one,
  by the standard model.

## Points and what formulas say

- `[WHY]` `point_of(h, t)` is one parameter for all terms that h makes equal, by global choice. So equality of points is "=", and equations can be used for
  rewriting.
- `reading` gives for a formula c the statement about points that is equivalent to "c is in h". Definitions stay closed: `add_point_symbol` makes for each
  symbol f of terms a symbol `point_f`, at the first use. `[WHY]` Opened, a rule has thousands of symbols.
- So for a symbol f of trees, `number_f` is its term in PA, `point_f` the point of this term, and `point_number_f` belongs to the code of the term. If q is a
  quotation of n, `point_number_f(q)` is a quotation of `point_f(n)`.
- The variables r and r' (`closed_variables`) stand for closed terms in a formula, such as quotations of given trees. The theorem is instantiated afterwards.
- Lemmas about symbols (`value_lemmas`, `tree_lemmas`, `put_lemmas`, `quote_lemmas`) are made once for each symbol. `[WHY]` Without them the time for a
  nested term grows with the square of its size, or worse: put_absent took 27 s and takes 0.3 s.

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
- `true_is_reflected`: each true number is reflected, by induction along all 50 rules. With "f is a proof of a" for n this is the third condition.
- The same is not proved for false numbers. It is what a selector for the consistency scheme of PA needs: if x is no proof of ⊥, PA proves so for the
  quotation of x.

## Fixed points

- `provability_has_fixed_points` is about all sets a, as `hasFixedPoints` wants. `[WHY]` The diagonal lemma speaks of codes only. It is used for the formula
  "w is the number of a pair (y, u), and (y ⟶ a) is not provable", which contains the quotation of `tree_part(a)` and not a. This gives a code g with
  g ⟷ "(g ⟶ a) is provable", and g ⟶ a is the fixed point.
