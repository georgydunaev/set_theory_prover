# program/mktds/mktds_two_sequences.ML, mktds_formula_levels.ML, mktds_quantifier_prefix.ML, mktds_prefix_truth.ML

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
