# program/mktds/mktds_two_sequences.ML, mktds_formula_levels.ML, mktds_quantifier_prefix.ML, mktds_prefix_truth.ML, mktds_evaluation_formulas.ML, mktds_evaluation_steps.ML, mktds_evaluation_joins.ML, mktds_evaluation_values.ML, mktds_evaluation_conditions.ML, mktds_values_agreement.ML, mktds_evaluation_truth.ML, mktds_evaluation_bounded.ML, mktds_evaluation_levels.ML, mktds_sigma_truth.ML, mktds_pi_truth_level.ML, mktds_variable_lists.ML, mktds_variable_list_values.ML, mktds_sigma_truth_in_arithmetic.ML

The levels Σₙ and Πₙ of the formulas of Peano arithmetic, and formulas with n quantifiers that alternate. They serve the truth definition for Σₙ formulas.

## Levels

- `sigma_formulas(n)` and `pi_formulas(n)` are classes of codes, defined by what a formula looks like. A formula that is only equivalent to a Σₙ formula is not in the class.
- `[WHY]` A block of quantifiers of one kind counts as one step: `formulas_by_some` puts any number of ∃ before a formula, also none. So Πₙ is included in Σₙ₊₁, and no pairs are
  needed to join two quantifiers.
- `[WHY]` The two sequences are defined together, because each step needs the other kind. `MKTDSTwoSequences` keeps both in one class (`both_of`) and uses the recursion of
  `mktds_arithmetic_model.ML`. The same function gives the prefixes, the lists of moves and the wins.
- `[WHY]` A bound t of ∀y ≤ t has neither y nor z free (`bounds_for`): the code is ∀y. ∀z. (y + z = t ⟶ c), so with y in t it would not mean a bound.
- `[WHY]` `sigma_by_blocks` says that the formula under a whole block does not begin with ∃. A truth definition takes quantifiers off a formula in this way, and needs to know
  what is left at the next symbol. It needs that a bounded formula never has the form ∃y. d, and that a bounded formula ∀y ≤ t is made by two ∀ from a formula that does not begin with ∀.
- `[WHY]` `bounded_of` keeps the theorems without hypotheses: a large formula has the same parts many times.

## Prefix

- `[WHY]` The names of the variables of the moves have five bits and more, all other names of formulas at most four. They end in 11110 and the parameters in 11111, so they are no
  parameters. That m_n is none of the names before it comes from the order of the trees (`isBelow`).
- m_(n − 1) belongs to the first quantifier and m_0 to the last. So the formula for n + 1 has the one for n as a part, with the same variables.
- `[WHY]` `prefix_levels` proves for the prefixes that begin with ∀ only Σₙ₊₂ and not Πₙ₊₁: for n = 0 there is no quantifier, and the formula itself is Σ₁.
- The theorem about wins does not mention what the formula f says. `movesDecide` is its hypothesis: for each choice of the moves, f is true exactly if the list of the moves is in
  the set x. A set x of points stands for this property, because the classes of wins have sets as members.
- `[WHY]` In `movesDecide` the value v of the list is a variable with the condition `hasValue`: an assignment may give no value to a variable (∅), and then the list has none.

## Evaluations

- An entry ((x, e), (s, b)) says: the term or formula with the number x has at the list e, with the moves s, the value b. An evaluation is a finite set in which each entry
  comes from others by one of 20 rules.
- `[WHY]` x and e are one pair, because the truth formula has one free variable `n_` for both. So `code_for_term` serves here as it does for the other truth definition.
- `[WHY]` The rules are written once and read twice, for terms of PA (`in_pa`) and for points of an extension (`in_points`). Two lists could differ in one place without notice.
- `[WHY]` All quantifiers of `code_evaluation` have the bound c_, a part of the certificate that no entry exceeds, because the parts of an entry are not greater than the entry. So the
  formula is bounded, and `code_true_after` is Σ₁.
- `[WHY]` The rules for quantifiers give only the value 1. A formula with unbounded quantifiers that is false has no entry at all; the value 0 is needed only under → and for
  bounded formulas.
- `[WHY]` One move is a list of values for a whole block of equal quantifiers. A move is passed when the formula does not begin with its quantifier. So a Σₙ formula with blocks
  of any length needs only n moves, and also a formula with fewer blocks is read by the same formula.
- `[WHY]` For ∀ there is a rule for a move that is no pair: a list that ends before the block does. It gives the value 1, so such a move of ∀ loses the game and does no harm.
- `[WHY]` The entries for a bounded quantifier can be nonstandardly many. `all_have_one_evaluation` joins their evaluations by an induction inside the extension.
- `[WHY]` The readings of the step formulas are proved once for a variable assignment (`evaluation_reading`). A reading at each use took about 30 seconds.

## Truth

- `givesValuesOf(h, e, s)` connects a list e, a point that may be nonstandard, with an assignment s. At a name that is not in the list the value is 0.
- `levels_are_won`: a Σₙ formula is true exactly if its winning moves are a win. With `prefix_is_true_iff_win` this is what `sigma_truth(n)` says.
- `[WHY]` The free variables of a formula c come into `sigma_truth(n)` by a term t of `variable_lists`. It has the quotation of each name and the variable itself, so PA ⊢ sigma_truth(n)(⌜c⌝, t) ↔ c is
  a theorem with free variables, not one for each instance.
- `[WHY]` `n_` is in no list: `code_for_term(A, b)` is ∀n_ (n_ = b → A), and a variable n_ in b would be bound. `lists_cover_formulas` shows that this is the only restriction.
- `[WHY]` `true_for_all_values`: a formula with free variables is in the extension if it is true for all points in the place of the variables of a list. By induction on the list:
  ∀y. c is then in the extension, and from it c.
- `[WHY]` `list_induction` is proved in its file and not with `K.least_induction`: that a longer list is a set needs that y has a quotation.
- `[WHY]` pi_truth(0) is Σ₁ and has no quantifier for a move, so `pi_truth_has_level` speaks of n + 1: pi_truth(n + 1) is Π₍ₙ₊₂₎.
