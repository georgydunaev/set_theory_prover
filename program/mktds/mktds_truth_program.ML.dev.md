# mktds_truth_program.ML and the files it uses: one function for the proofs of Proposition 1

Plan: `docs/want/plans/archive/PLAN_20_ONE_FUNCTION_FOR_TRUTH.md`. The end theorems are `program_for_sigma` and `program_for_pi`: one tree program p computes, from the
numeral of n and a code of a formula c of the level Σₙ (Πₙ), a list t of the variables of c and a proof in PA of "the truth formula says of c and t what c says".
`truth_is_correct` proves by completeness only that such a proof exists. The tree programs are the primitive recursive functions (`mktds_number_functions.ML`).

## The way
1. Theorems of PA without a parameter for the formula are proved by completeness: how the evaluations treat each symbol (`mktds_truth_clauses.ML`,
   `mktds_truth_connectives.ML`, `mktds_truth_bounded.ML`), and what the first move does (`mktds_truth_prefix_facts.ML`). A program then makes all instances.
2. Rules are programs that take proofs and give proofs (`mktds_rule_programs.ML`, `mktds_quantifier_rules.ML`, `mktds_truth_rules.ML`).
3. Programs read codes (`mktds_code_recursion*.ML`) and lists of names (`mktds_list_programs*.ML`).
4. A recursion along the formula (`mktds_truth_recursion*.ML`) makes for each part a record: proofs of its values, and a table of its truth proofs for the levels
   0, ..., n. The statements of the parts are values of `mktds_truth_program_statements.ML` and `mktds_truth_recursion_statements.ML`.

## Statements
- [WHY] A program cannot tell ∅ from {∅}, so it gets a code of the formula, not the formula. So it cannot make the quotation of a tree from the tree either: where a
  proof has a quotation in it, a closed term q is one more input in the place of the quotation.
- [WHY] No input of a program is called w or k: "the program k gives a result w with q(w)" has these names for its own variables, and would catch the input.
- [WHY] The variable for the list of values, and the free variables of theorems about all lists, are parameters. A formula has no parameters, so none of its variables
  is caught or replaced.
- [WHY] The records have a table for all levels, since c at the level n + 1 needs c at the level n of the other kind, and its part at the level n + 1.

## Theorems of PA and their instances
- [WHY] Completeness is there only for plain formulas, and a parameter is no plain name. So a theorem is proved with plain names first and renamed in PA.
- [WHY] `pa_pair` has its arguments more than once in its definition, so a program that follows the opened term is exponential in its depth.
  `mktds_symbol_programs.ML` opens each symbol once, by a lemma. For the same reason "u is a term", "u is a code" have one lemma for each symbol.
- [WHY] An equation and a bounded "for all" need that a value is unique. This is an induction on the number of the formula in a complete extension.
- [WHY] The names of the theorem on the first move are x1, ..., x5, v7, v8: no formula of the evaluations binds them, so terms can be put for them.
- [WHY] A move that is no pair counts as any pair ("if m is a pair, then m = (v, k)"), so each move can be written with a value v and a rest k.
- [WHY] The name y of a quantifier is put in only at the end: it is an input and may be the name of a move.
- [WHY] The recursion on n gives trees in each case, and says that they are proofs only if no earlier move is free in the assumption. This condition depends on
  n, so it cannot be a premise of the recursion.

## Rules
- The program of a rule is its derivation without assumptions: these are removed by `axiom_k` and `axiom_s`, as in `mktds_proof_codes.ML`.
- [WHY] Generalisation is a recursion on the proof. Its tag does not show a program whether it is an axiom, but its second part does: an axiom is the code of an
  application or a binder, ((l, m), w) with a leaf m, and for modus ponens a pair is at this place. The recursion gives the proved formula too, since the axiom of
  distribution needs it.
- [WHY] Long rules are made of short ones: the time for one derivation grows with the square of its length (one took 30 s, now 1 s).

## Codes and lists
- [WHY] A symbol such as + is a pair of pairs, so the parts of a term are several steps below it. Each value is stored together with the values of the parts
  (`isStoredRecursion`), and the step finds the results of deep parts there.
- [WHY] A program is one closed term, the same in all cases of a proof. In a branch that is not taken the run has a result of which nothing is known ("guessed").
- [WHY] (z, r) is a code of a pair only if the code z is a pair, so some programs first make from a code one that is a pair.
- [WHY] A list of names may have a name twice, so the program that lists the names need not compare them.
- [WHY] The term of a list and the formula of its values are unique: the statements speak of each such term and formula, while the program gives one.

## The recursion along the formula
- [WHY] A record keeps the input that the recursion had for c. ∃y. d is (∀y. (d ⟶ ⊥)) ⟶ ⊥, so the step for an implication needs the record of d, three levels
  deeper; a bounded "for all" needs the record of its bound, five levels deeper.
- [WHY] The induction may use the claim for all parts of c, however deep (`trees_by_parts`). The class of all parts is not computed: some class with c that has with
  each pair its two parts is enough.
- [WHY] A program is chosen before its input, but what it proves holds only for right inputs. So a step runs each part without conditions, with an unknown result
  (the tool "call"); what the part proves is taken from its law afterwards, since a program has one result for an input.
- [WHY] An implication is asked if it begins with "for some", and the answer chooses between two tables. Both are always computed, so the program is the same in both cases.
- [WHY] The facts on the parts of formulas are proved by an induction whose claim speaks of every form: if c has this form, its parts are members.
- At the end the list t is put for the variable of the list, and `list_knows_its_values` proves the assumption for t.

## Limits
- The function gets a code of the formula. Its variables, free or bound, have object names: plain names other than the variable of the truth formulas.
- Some helper theorems of the files mktds_truth_prefix_*.ML have up to 478 symbols; they are not in the list of theorems.
