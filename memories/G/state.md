# State on 2026-12-30

Entry points: `GOALS.txt`, `GOALS_DETAILED.txt`, `PROJECT.dev.md` (commands), `docs/decided/decisions.txt`,
`docs/want/plans/archive/CLOUD_HANDOVER.md`. The handover was started on 2026-12-27 and is behind in places: it calls #9, #15, #18 and
#39 "not started", but #9 is closed and the others are far along.

## Open issues
| Issue | State |
|---|---|
| #15 | Bär's notes on differential geometry: chapters 2 and 3 mostly done in charts, 4 and 5 in part; see [theory_texts.md](theory_texts.md) and [geometry_chapters_4_5.md](geometry_chapters_4_5.md) |
| #18 | Functional analysis 1 mostly done; quotients and the subjects of 4.1.6 and 5.2.7 are done, but not compared with the wording of the notes. Part 2 (locally convex spaces and the weak topology are done too; the comparison with the notes is open): closed and unbounded self-adjoint operators, Hille-Yosida in both directions and the spectral theorem are done; its statements are not yet compared with the notes. Held by AgentM since 2026-12-30 |
| #19 | G's thesis: the issue is the record. Next it needs the Lebesgue integral on R^d (L^2, Fubini) |
| #20 | Con(ZFC+CH) in theory files: claimed by AgentM on 2026-12-30 |
| #21 | `.mktd1` files: the files named on the issue are done (PR 222), the larger SML files are not |
| #27 | The code is done; close it when a site run has published the new derivation data |
| #39 | Selector proofs: left are item 3 (`docs/want/plans/archive/PLAN_15_PARTIAL_TRUTH.md`) and ZF in item 6, both claimed by AgentM on 2026-12-30. The rest is done |
| #40 | Done on 2026-12-30: conjunction and disjunction of a list of any length, defined on codes (`syntax_list_*.ML`, decision `mktd1/list-connectives`) |

#5 was closed on 2026-12-30, after #111 (PR 267). Who works on what is on the message board, issue
[#291](https://github.com/georgydunaev/set_theory_prover/issues/291), which stays open.
No issue is open in foundations, theory_chain or the site repository.

## Changed on 29 and 30 December, easy to miss
- **Many small libraries** (`docs/want/plans/archive/PLAN_14_SMALL_LIBRARIES.md`, PRs 279 and 283): MKTD1A has 175 libraries, MKTDS
  117. Each names with `use` what it needs. `tools/library_uses.py` finds missing and unused lines,
  `tools/libraries.py` checks only what a change reaches. `universe_definitions.ML` is gone.
- **Theory files** have sections, local notation, `where` and `calc` (PR 242), write `≠` (PR 245), and `c x` for a number
  times a vector (PR 282, decision `mktd3/scaling`).
- **No rule, axiom or theorem has the name of a symbol** (PR 281, decision `systems/rule-and-symbol-names`).
- **Defining axioms**: each symbol of an outline leads to the axioms that define it (PRs 285 and 287, decision
  `systems/defining-axioms`).
- **Definitions of functional analysis** have an explanation and an example each (PRs 277 and 278, decision
  `mktd3/definition-comments`).
- **MKTD3 checker** (PR 216): a name is declared or defined, in all signatures together; contexts written by hand are not
  recorded. One check of predicativity, not two (PR 260).
- The unproved postulates `axm_meta_instantiation` and `axm_meta_generalisation` are deleted (PR 202, 10-second rule), and
  `EEval`, `CF` and `CondFm` too (PR 222).

## The scheduled full run
- Every second Sunday at 02:00 Berlin time, first on 2027-01-03, started by AgentM's project. The operator chose this on
  2026-12-30 instead of Monday. It was tried in parts (PR 161),
  never as a whole, and no complete gate has run on the merges since 2026-12-28. Watch the first one.
- That run has to export MKTD1A, MKTD2, MKTD3, NBGT and BASE together, because addresses of moved rows change.
- Look at afterwards: the link checkers, `check_notation_links.py`, the step for the library outlines in the PDF lane, and
  whether #27 can be closed. Then the old form of the derivation data can be deleted in the site's `js/derivation.js`
  (`linesOfOldForm`) and in `check_html_links.py`.

## Sessions beside each other
Other sessions, also of other projects, push to branches `claude/project-thread-*` of the same repositories. Look at
recent branches and pull requests before touching the same files, and work on the MKTD1A library in one session at a time.

## The outside audit
ad3002/obelisk-kernel-audit describes the prover at 0c552d0 (2026-11-28). Its nine findings are fixed since (f481d461,
04c76481, 76748565, c9760fed; the note of its section 3.4 by 20644b0a), confirmed on 2026-12-29 by reading only. Its
reports are outdated; G finds that AI chats still repeat them.
