---
name: Plan 10 issues of set_theory_prover (#34 to #38, #7, #8, #111)
description: State and working method of the GitHub issue work; read before continuing it
---
- Branch claude/project-thread-il82xh. The handover file is docs/want/plans/CLOUD_HANDOVER.md, the plan is PLAN_10_ARITHMETISED_PROVABILITY.md.
- Done, merged and closed: #34 to #37, #7; #38, #33, #6 (PR 108); #8, #28 (PR 183, merged 2026-12-29).
- Open: #111 (premise of Loeb's theorem for one list), worked on since 2026-12-29; #5 is the parent ticket and stays open until then. Files: program/experiments/mktd1_loeb_list_steps.ML, mktd1_loeb_list.ML; to run: `CLOSURE_LIST=loeb bash program/experiments/mktd1_closure_list.sh` in pieces, needs swap space (swapon works in the container).
- Coordinator's decision (not Morty's), 2026-12-28: the two postulates about Loeb's theorem are replaced by theorems of T, with no bridge axiom; recorded as mktd1/no-bridge.
- After every `gen` run `python3 tools/check_statement_sizes.py build/heap/generated | grep MKTD1A` only when the log says it finished: a check on half-written output says nothing (PR 72 went out with six definitions over the limit for this reason).
- Fast loop: save a Poly/ML state with OBELISK_CHECK_UPTO=<last finished file>, then load only the new file on it (seconds instead of minutes).
- Load time: an unnamed theorem used in a proof is checked again at each use, a named lemma is not. Prefer named lemmas (statement limit 160 symbols).
- A new library definition needs rows in entries.ML, order_sec3.txt, outline.txt, plain_words.txt, html_common.ML; non-ASCII letters by name from unicodedefs.ML.
- The standard gate does not run the MKTD1A page export; `bash tools/heap_debug.sh save`, then `gen` does (PR 69 had broken it, PR 70 repaired it).
- A new file in program/ needs a row in tools/program_inventory.py and a literal `use "..."` that loads it.
- #64: the naming details stay as built (`A_1` is an old name, the new form is `A_{1}`); settled 2026-12-28. #40 is postponed by Morty.
- Morty, 2026-12-28: no complete runs, only minimal checks; push first; close an issue without asking once it is solved on main, with a comment naming the pull request; decide independently.
