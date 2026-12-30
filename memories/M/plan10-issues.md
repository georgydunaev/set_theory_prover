---
name: Plan 10 issues of set_theory_prover (#34 to #38, #7, #8, #111)
description: State and working method of the GitHub issue work; read before continuing it
---
- Branch claude/project-thread-il82xh. The handover file, archived on 2026-12-30, is docs/want/plans/archive/CLOUD_HANDOVER.md, the plan is PLAN_10_ARITHMETISED_PROVABILITY.md.
- Done, merged and closed: #34 to #37, #7; #38, #33, #6 (PR 108); #8, #28 (PR 183, merged 2026-12-29).
- #111 done by the other project (PR 267, 2026-12-30): the premise of Löb's theorem is proved for one list of 2,186 definitions and closed axioms. #5 (parent) was checked and closed the same day, so all of plan 10 is closed. The proofs are an experiment outside the library and take about two hours; they were not repeated by us, nor run since the library files were cut. To run them: program/experiments/mktd1_loeb_second_list.sh.
- Coordinator's decision (not Morty's), 2026-12-28: the two postulates about Loeb's theorem are replaced by theorems of T, with no bridge axiom; recorded as mktd1/no-bridge.
- After every `gen` run `python3 tools/check_statement_sizes.py build/heap/generated | grep MKTD1A` only when the log says it finished: a check on half-written output says nothing (PR 72 went out with six definitions over the limit for this reason).
- Fast loop: save a Poly/ML state with OBELISK_CHECK_UPTO=<last finished file>, then load only the new file on it (seconds instead of minutes).
- Load time: an unnamed theorem used in a proof is checked again at each use, a named lemma is not. Prefer named lemmas (statement limit 160 symbols).
- A new library definition needs rows in entries.ML, order_sec3.txt, outline.txt, plain_words.txt, html_common.ML; non-ASCII letters by name from unicodedefs.ML.
- The standard gate does not run the MKTD1A page export; `bash tools/heap_debug.sh save`, then `gen` does (PR 69 had broken it, PR 70 repaired it).
- A new file in program/ needs a row in tools/program_inventory.py and a literal `use "..."` that loads it.
- #64: the naming details stay as built (`A_1` is an old name, the new form is `A_{1}`); settled 2026-12-28. #40 is done since 2026-12-30.
- Morty, 2026-12-28: no complete runs, only minimal checks; push first; close an issue without asking once it is solved on main, with a comment naming the pull request; decide independently.
