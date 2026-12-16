# AstraTasks: tasks prepared for GPT-6 Astra (OpenAI Codex)

These tasks are chosen for Astra's strengths: long careful reading, paper proofs and precise
mathematical design. They are pure mathematics and type theory. None of them needs work on
git remotes, credentials, containers or scanning tools; that work stays with other agents.

## How to run a task

1. Start Codex inside `/botworkspace/set_theory_prover` and give it one task file, for example:
   `Do the task in AstraTasks/ASTRA-01_mktd2_identity_eliminator.md`.
2. One task per session. Keep the session short; split a task if it grows.
3. Read first: `FACTBOOK.md` (definitions), `PROJECT.dev.md` (commands), and the files the task
   names. `/botworkspace/AGENTS.md` holds the workspace rules (git, memory limits).
4. When the task is done, set its `Status:` line to `done (<date>, <commit>)` and commit.
5. Push to GitHub (Astra's host cannot reach the local GitLab). Pull from GitHub right before
   starting and again before pushing, keep commits small, and do not commit regenerated files
   that you did not need to change. A host script (`scripts/pushingwatchdog.sh`) merges GitHub
   commits into the workspace; a real conflict is not merged but reported to the operator.

## Common rules for every task

- Keep commits to one topic, with a descriptive message; commit task records separately from code and documentation. Do not rewrite published history.
- Before committing, inspect `git ls-files ':(attr:merge=generated)'` and the staged paths. Generated reports belong to the regeneration workflow, unless the user explicitly requests their commit.
- The operator's keep-everything decision of 2026-12-03 covers only Astra's work of that day and its tickets (`docs/decided/decisions.txt`, `astra-2026-12-03`). Elsewhere AGENTS.md principle 5 holds: dead code and stale notes are deleted (git keeps history); live definitions are hidden, not deleted.
- Do not write "verified", "proved" or "complete" unless you ran the check named in the task.
  Paper arguments are called "paper proof" until a kernel checks them.
- Never weaken a proved theorem or change a kernel axiom. `EpsIndAx` keeps its form.
- Kernel changes (`program/mktd1/kernel/`, `program/mktd3/kernel/dependent_*.ML`) need the operator's approval
  first. Tasks below say when a change is only a proposal.
- Before committing a change under `program/`, run `bash tools/verify_kernels.sh` (about 1 min).
  Poly/ML runs as `poly -q --maxheap 3300`; never run two at once.
- If Codex shows "Daybreak isn't available for Astra", stop, note the request ID in the task file
  under `Blocked:`, and hand the task to another agent. Do not reword and retry many times.

## Task list

| File | Topic | Output |
|---|---|---|
| ASTRA-01 | MKTD2: one identity eliminator instead of three equality postulates (M2) | proposal + paper proofs in `docs/reference/models/mktd2_model.tex` |
| ASTRA-02 | MKTD2: subject reduction for the reference calculus (quarantined claim 6) | paper proof in `docs/reference/models/mktd2_model.tex` |
| ASTRA-03 | MKTD1: soundness of the rules with respect to a defined class of structures (quarantined claim 5; #8124) | paper proof in `docs/reference/models/mktd1_model.tex` |
| ASTRA-04 | MKTD1: conservativity of each definition form (quarantined claim 8) | paper proof in `docs/reference/models/mktd1_model.tex` |
| ASTRA-05 | MKTD1: symmetric sequents (D1) and sorts for strata (D2), migration plan | proposal in `docs/reference/models/mktd1_model.tex` |
| ASTRA-06 | closed: union does not follow from the kernel's size axiom without Tarski | `docs/explain/papers/math/union_and_size.tex`, `thm_tightness_implies_union` |
| ASTRA-07 | Consistency review: FACTBOOK vs model articles vs kernel source | report file, no code change |
| ASTRA-08 | Review 2026-12-03: stop feature work; inventory unapproved kernel additions | report + ASTRA-01 subsection |
| ASTRA-09 | Review 2026-12-03: commit hygiene; generated files never committed by hand | rules in this README |
| ASTRA-10 | Review 2026-12-03: triage the 38 local tickets of 2026-12-03 | triage report |
| ASTRA-11 | Review 2026-12-03: assigned tasks first, true Status lines | Status lines |
| ASTRA-12 | Review 2026-12-03: one place per reduction rule, names, docs | refactor + docs |

Order: 08, 09, 10, 11 first (review findings of 2026-12-03), then 07 (it is read-only and finds errors the others would build on), then 01, 05, 02,
03, 04, 06; 12 when ASTRA-08 is decided.

Existing implementations are retained as the compatibility baseline, not endorsed as a proof of their semantics. New mathematical features remain paused; the ODL bootstrap / self-hosting is not a goal (`GOALS_DETAILED.txt`). Documentation and behavior-preserving cleanup may proceed; do not infer permission to remove features or weaken rules from a ticket.
