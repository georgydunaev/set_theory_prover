# State of the work

One place to see what is being done and what is open. It holds links, not copies, so little here can become old.

## Now

| Question | Where |
|---|---|
| Who works on what at this moment | the board, issue [#291](https://github.com/georgydunaev/set_theory_prover/issues/291) |
| What is open | [the open issues](https://github.com/georgydunaev/set_theory_prover/issues) |
| What the project aims at, and how far it is | `GOALS.txt`, `GOALS_DETAILED.txt`; proposed requirements for a release: `docs/want/REQUIREMENTS.txt` |
| What the operator decided about the way of working | `docs/decided/how_we_work.md`, word for word |
| What was decided about the systems | `docs/decided/decisions.txt` |
| What the sessions of the two Claude projects have learned | `memories/M/`, `memories/G/` (copies that can be old) |

## Plans that are open

| Plan | What is left |
|---|---|
| [5: one table of axioms](plans/PLAN_5_AXIOM_TABLE.md) | a proposal, not decided |
| [8: how a mathematician states a lemma](plans/PLAN_8_LEMMA_INPUT.md) | points 3 and 4 and the experiment |
| [9: MKTD1A without metavariables](plans/PLAN_9_NO_METAVARIABLES.md) | parts of steps 3, 7, 8, 10 and 12; `axm_meta_conecessitation` and `def_class_conditional` are still postulates |
| [11: theory files as the source](plans/PLAN_11_THEORY_FILES.md) | steps 5 to 8 |
| [12: the library of MKTD1A as `.mktd1` files](plans/PLAN_12_MKTD1A_SOURCE.md) | the larger SML files, one after the other (#21) |
| [Self-hosting](SELF_HOSTING_PLAN.md) | see its last sections |

**Finished plans** are in `plans/archive/`: 7, 10, 13, 14, 15, 16, 17 and 18, and the handover of December 2026. They stay because code and decisions cite them;
where a text still names `docs/want/plans/PLAN_N...` for one of them, look there. A plan that is finished moves there, and its row here goes.

## Open, and in no issue

- The complete run of every second Sunday has never been tried as a whole; the first is on 3 January 2027. Look at its result.
- That run will report statements above the limit of 160 symbols: in MKTD3 `dp_projection`, `PartialOrder`, `Equivalence`, `w_rec_computation` and `w_ind_computation`
  (166 to 198, measured in December 2026). They have to be split.
- Theory files that can still be cut into smaller ones: the end of [plan 14](plans/archive/PLAN_14_SMALL_LIBRARIES.md).
- Stage B of [plan 15](plans/archive/PLAN_15_PARTIAL_TRUTH.md), the selector as a function, is not built; its issue #39 is closed.
- Points for later of the theory factory: the end of [plan 13](plans/archive/PLAN_13_THEORY_FACTORY.md).
- Expressions and Hoare rules (#59, closed): more operators, and the completeness of the Hoare rules.
- The repository foundations has the branch `fix/thm-right-in-sound-citation` with one commit of 15 December 2026 that is not on `main` and was not examined.

A point that somebody starts to work on becomes an issue, and its line here goes.
