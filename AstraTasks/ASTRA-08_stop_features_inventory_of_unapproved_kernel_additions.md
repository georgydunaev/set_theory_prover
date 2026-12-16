# ASTRA-08: Stop adding features; inventory the kernel additions of 2026-12-03 for the operator

Status: done (2026-12-03; inventory and M2 subsection aaaa45e; existing work preserved by user instruction)
Priority: highest (do this before any other Astra task)
Reviewer: operator's local agent, 2026-12-03

## What went wrong

`docs/decided/decisions.txt` (committed 549775c, 15:10 CET, which is the base of Astra's first commit
a9118d3) says: "the operator asked to stop adding features and to clean the existing code
instead; M2, M4 and D8 wait behind that cleanup". `AstraTasks/README.md` says kernel changes
(`program/mktd3/kernel/dependent_*.ML`) need the operator's approval first, and ASTRA-01 says explicitly
"No kernel change in this task: the operator decides after reading the proposal".

Between 14:57 and 17:35 UTC Astra nevertheless added to the MKTD2 kernel, without approval:

| Commit | Addition |
|---|---|
| 48e6498 | `Transport` (M2, identity eliminator into Prop); the 5 equality postulates removed from the context and replaced by closed terms in `verified_theorems.ML` |
| 333e264 | `TList`, `Nil`, `Cons`, `ListRec`; `dependent_computation.ML` (normal-form inspector); full normalisation changes in `dependent_eval.ML` |
| 6d22f1d | `TSum`, `InL`, `InR`, `SumRec`, `TTree`, `Leaf`, `Branch`, `TreeRec` |
| 3bdfa6c, 48e6498, 333e264, 1cff2e1, 6d22f1d | the "ODL bootstrap": `odl_module.ML`, `examples/bootstrap/*.odl`, `tools/run_odl*.{ML,sh,py}`, an instruction VM, a K/S/MP checker written in ODL, `docs/want/SELF_HOSTING_PLAN.md`, `docs/BOOTSTRAP*.md`, `docs/reference/bootstrap/COMPUTATION_CONTRACT.md` |

Self-hosting / bootstrapping is not a goal in `GOALS.txt` or `GOALS_DETAILED.txt`. Every new
`Term` constructor enlarges the trusted kernel and must be handled in `subst`, three evaluators,
`alphaEq`, `conv`, the exporters and the HTML generator.

Only `Transport` matches an operator decision (M2: "one transport rule into Prop"), and even
that one was scheduled after the cleanup.

## Task

1. Add no further constructors, tools or documents of this kind until the operator answers.
2. Write `AstraTasks/reports/ASTRA-08_inventory.md`, one row per addition above:
   purpose in one plain sentence; files touched; tests that exercise it; which theorem, library
   entry or page uses it (or "nothing"); a recommendation: keep / hide (unregistered, not shown)
   / revert. Keep it short and in plain language (the operator finds dense reports hard to read).
3. For `Transport`: write the ASTRA-01 proposal subsection in `docs/reference/models/mktd2_model.tex`
   *describing what is now implemented* (typing rule, reduction `transport(refl) -> px`, the
   closed proofs of sym/trans/subst/cong, the confluence argument with beta). Mark it
   "for review".
4. Do not revert or delete anything yourself (AGENTS.md principle 5: live definitions are
   hidden, not deleted; the operator decides).

## Done when

The inventory exists, every addition has a recommendation, ASTRA-01's subsection exists and
`bash tools/build_models.sh` succeeds; no new kernel constructor appeared after this ticket.
