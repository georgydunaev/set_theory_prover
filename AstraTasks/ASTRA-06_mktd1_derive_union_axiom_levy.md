# ASTRA-06: MKTD1, plan to derive `UnionSetAx` from limitation of size (Levy)

Status: closed (2026-12-14): not derivable as stated. `SizeLimAx` compares cardinals and, with the other
class axioms but without `TarskiAx`, does not prove unions (`docs/explain/papers/math/union_and_size.tex`, paper proof). `thm_union` is
proved from `TarskiAx`; `thm_tightness_implies_union` proves it from tightness of V without `TarskiAx`.

## Background

FACTBOOK §3: `UnionSetAx` (3.100, "the union of a set is a set") is primitive, but Azriel Levy's
argument derives it from limitation of size, powerset, heredity and pairing
(`../foundations/080_azriel_levi_union_thm.tex`, `thm:unionisset`). It stays primitive until the
derivation is in the kernel. The paper proof in the book uses a global choice symbol
(`def:globalchoice`); in MK, global choice follows from limitation of size, and that step must
be part of the plan. The companion task `foundations/AstraTasks/ASTRA-F01` checks the paper proof.

Read: FACTBOOK §3; `../foundations/080_azriel_levi_union_thm.tex`;
`program/mktd1/kernel/05_rules.ML` (`SizeLimAx`, `PowSetAx`, `HeredityAx`, `PairSetAx`);
`program/mktd1/library/foundations.ML`, `program/mktd1/library/entries.ML` (existing lemmas you can reuse).

## Task

1. Write the derivation as a numbered chain of lemmas, each with: statement, the axioms and
   earlier lemmas it uses, and whether an equivalent entry already exists in the library.
2. Build each lemma statement as an SML formula against the kernel and load it (formulas are
   typechecked in SML before they are written anywhere). Put the statements in a new file
   `program/mktd1/library/levy_union_plan.ML` that only states formulas, and load it after the kernel
   in a short Poly/ML run (`poly -q --maxheap 3300`, under 2 minutes).
3. Prove as many lemmas as you can in the kernel, starting from the bottom of the chain. Every
   proved lemma must pass `bash tools/verify_kernels.sh`.
4. Do **not** remove or change `UnionSetAx` in this task, even if the whole chain is proved.
   Report instead; the operator retires it.

## Output

`program/mktd1/library/levy_union_plan.ML` (statements, plus proofs where done), and a short status
table at the top of this task file: lemma, statement typechecks (yes/no), proved (yes/no).

## Done when

All statements typecheck and the gate passes. Proofs are a bonus, not a requirement.
