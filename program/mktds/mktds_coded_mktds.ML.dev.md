# program/mktds/mktds_quoted_language.ML, mktds_coded_mktds.ML, mktds_own_consistency.ML

MKTDS as a coded theory inside MKTDS, and its own consistency scheme. What this says about the paper: `docs/explain/SELECTOR_PROOFS.md`.

## The language

- The symbols that are coded are ∈, =, {x | p}, `choice`, falsity, implication, "for all", and defined symbols. `[WHY]` The pedestal has ¬, ∧, ∨, ⟷, ∃ and the bounded quantifiers as
  primitive symbols too, but says that its rules hold for their usual abbreviations. With the abbreviations no axioms for them are needed.
- `[WHY]` The axioms are made by the program from `MKTDSPedestal.axioms`, and the definitions from `MKTDSPedestal.definition`. A copy by hand could be wrong, and nothing would show it.
- `pedestal_codes`: for the axioms without a metavariable and for the definitions it is proved that the code is the one that the pedestal gives the formula.
- `[WHY]` One class of pairs (kind, expression) for terms and formulas together: a term {x | p} contains a formula. A sign that takes a term has a kind of its own, so one clause
  covers all signs with any number of arguments.

## The theory

- Rules: natural deduction becomes the axioms of propositional logic and of "for all", modus ponens, and that "for all y, a" is an axiom with a. `coded_generalisation` gives the rule
  of generalisation. That each derivation of the pedestal has a proof in the coded theory is a fact about the pedestal, and no theorem here says it.
- `[WHY]` Two theories. The formula "x is no proof of falsity in coded_mktds" uses the symbol `coded_mktds`. If its definition were an axiom of the theory itself, the definition of the theory
  would contain its own code. So the scheme is about `coded_mktds`, and is stated in `extended_mktds`, which has the needed definitions besides. The pedestal does the same: a
  definition is made when all before it exist.
- `[WHY]` The scheme speaks of trees, as for PA: only they have names in the language.

## What is not proved

That a formula of MKTDS is a provability operator for `extended_mktds`, with fixed points, and recognises proofs. For PA this took 50 of the 89 rules of `mktds_judgements.ML`; here the theory
itself can speak of proofs, but its proofs about them would have to be made as codes. So `own_scheme_provable` has hypotheses.

## Traps

- `open_def` gives new bound names, so a definition that is opened and closed again needs `open_def_with` with the names of the definition (`clauses_with`).
- A new axiom in the pedestal needs nothing here, if it has no unique existence.
