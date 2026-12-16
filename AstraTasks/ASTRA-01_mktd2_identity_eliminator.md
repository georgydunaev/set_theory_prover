# ASTRA-01: MKTD2, one identity eliminator instead of three equality postulates

Status: done (2026-12-03, aaaa45e; M2 review subsection and successful model builds)

## Background

`docs/reference/models/mktd2_model.tex`, section "Where the implementation departs", item **M2**:
`Id_A(t, u)` has formation and `refl` but no eliminator. Therefore `pst_eq_subst`, `pst_eq_sym`
and `pst_eq_trans` are postulated in the signature (for `Class` only). The reference calculus has one
eliminator, and the three postulates become theorems.

Read: `docs/reference/models/mktd2_model.tex` (whole file), `program/mktd3/kernel/dependent_typechecker.ML.dev.md`,
`program/mktd3/kernel/dependent_syntax.ML` (`datatype Term`), `docs/MKTD2_AXIOM_FOOTPRINT.txt`.

## Task

1. Choose the eliminator. Compare (a) full `J` into any sort and (b) transport into `Prop` only
   (`Id_A(t,u) → P t → P u` for `P : A → Prop`). Take into account: proof-irrelevant `Prop`,
   predicative `Type i`, no cumulativity (M6), classical postulates `pst_dneg_elim`, `pst_peirce`.
   Recommend one and give the reason in at most one paragraph.
2. Write its typing rule and its reduction rule (`elim(refl) ⟶ …`) in the style of the existing
   rules in the article (`\inferrule`).
3. Paper-prove `sym`, `trans` and `subst` from the chosen rule, as closed terms with their types.
4. Check that the new reduction does not break the article's conversion section (confluence of
   the added rule with β; say what is needed).
5. List the code that would change: new `Term` constructor, cases in `infer`/`check`/`eval`,
   library records that use the three postulates (from the footprint file).

## Output

A subsection "Proposal: identity eliminator (M2)" in `docs/reference/models/mktd2_model.tex`, marked
"for review". Build with `bash tools/build_models.sh` (must succeed). No kernel change in this
task: the operator decides after reading the proposal.

## Done when

The article builds, the subsection contains rules, reductions, three derivations and the
change list, and nothing in it is called "verified".
