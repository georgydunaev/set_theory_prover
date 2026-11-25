# Removed documents and files

Files removed from the tree because they were superseded, duplicated, stale or wrong. Nothing is
lost: restore any of them with

    git -C /botworkspace/set_theory_prover log --diff-filter=D --format=%h -1 -- <path>
    git -C /botworkspace/set_theory_prover show <hash>^:<path>

## 2026-11-24: rule-layer consolidation (workspace_config/CLARITY_PLAN_2026-11-24.md)

| Path | Why | Content now lives in |
|---|---|---|
| `HARDEST_INVARIANTS_REMINDER.md` | duplicated the FACTBOOK; required "STOP and escalate" for any conflict | `FACTBOOK.md` §4, `docs/PRESENTATION_RULES.md` |
| `rules.txt`, `.cursorrules` | old copies of user directives with stale paths and mandatory "Step 0" audits | `/botworkspace/AGENTS.md`, `catalog/user_directives.html` |
| `instructions.txt` | agent self-instructions describing a superseded Python/ReportLab pipeline with `data/theory_database.json` as source of truth | `PROJECT.dev.md`, `CAKEML_POLYML_GUIDE.md` |
| `TERMINOLOGY_AND_SEMANTICS.md` | overlapped FACTBOOK and glossary | `FACTBOOK.md` §4–§5; unique sections moved to `docs/glossary.md` §11–§12 |
| `PROJECT.md`, `ARCHITECTURE.md` | overviews with obsolete "Variant 1 (1st-Order)" naming and claims about subprojects | `README.md`, `PROJECT.dev.md` |
| `BUGREPORT.md` | October 2026 report of already-resolved items | git history; current issues are in GitLab |
| `question_from_another_ai_process/`, `uncertain_bugs/` | inter-agent notes and unconfirmed bug notes from October 2026 | GitLab issues |
| `probably-outdated/` | files the previous owner marked outdated; not loaded by anything | none |
| `variants/variant2_higher_order/verified_theorems.ML` | stale 93-record copy of `program/verified_theorems.ML` (239 records); loaded by nothing | `program/verified_theorems.ML` |
| `devsessions/session*.txt` | old session transcripts | none (`devsessions/proof_telemetry.jsonl` is kept) |
| `docs/LOGICAL_VULNERABILITIES_AND_WEAK_PLACES.md`, `docs/MATHEMATICAL_ANALYSIS_AND_OPEN_QUESTIONS.md`, `docs/UNFINISHED_IMPORTANT_TASKS.md`, `docs/CRITICAL_TICKETS_AUDIT_REPORT.md` | October-November 2026 reports with no status tracking. Items verified as fixed were dropped (e.g. the non-injective cardinal order: `DefCardLessEq` now requires `f injective`); unverified items moved to a GitLab carry-over issue | GitLab #8091 (project 3) |
| `docs/STEP_BY_STEP_PROOF_DERIVATIONS_TKT_601.md`, `docs/MKTD1_KERNEL_AUDIT.md` | point-in-time audits with hand-written counts; parts became false (e.g. the V closure lemmas no longer use `VUniverseAx`) | `program/types/*.ML` and the generated `theory_db.json` |
| `docs/ARGON_ARCHITECTURAL_BLUEPRINT_AND_ROADMAP.md`, `docs/architecture_sml_pivot.md`, `docs/metaprogramming_and_code_generation_architecture.md`, `docs/SEMANTICS_AND_NOTATION_DECOUPLING_DRAFT.md` | superseded architecture notes and drafts from October-November 2026 | `README.md`, `PROJECT.dev.md`, `FACTBOOK.md`, `NOTATION.txt`, `docs/PLAN_1..3` |
| `program/approaches/`, `program/DEPRECATED/` | not loaded | moved to `archive/` (not deleted) |
| `docs/AUDIT_2026-11-24_CROSS_REPO_TOP_PROBLEMS.md` (2026-11-25) | point-in-time audit; P1-P3, P5, P7, P8 are fixed, so it described the code wrongly | open items: P9 GitLab #8086 (site), P10 #8089 (foundations), P6 new foundations ticket; P4 is settled by `AGENTS.md` section 6 (`tools/verify_kernels.sh` is the gate) |

`docs/MKTD2_CONSTRUCTIVE_CATALOG.md` was renamed `docs/MKTD2_CATALOG.md`: MKTD2 is classical (FACTBOOK §1).
