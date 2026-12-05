# archive/

Code that is no longer loaded by either kernel, the library, the generators or the test suite.
It is kept for reference and is not maintained: paths inside these files may be stale.

| Path | What it is |
|---|---|
| `approaches/` | alternative prototype implementations (lambda-calculus strings, early checker prototype, classic checker, foundations approach), formerly `program/approaches/` |
| `DEPRECATED/` | discontinued versions of the checker (e.g. the higher-order newchecker), formerly `program/DEPRECATED/` |
| `tests/` | Python tests that exercised only the code above (`test_curated_tickets.py`, `test_multi_approach_subprojects.py`, `test_andr_tactic.py`) |
| `commented_blocks/` | historical commented-out blocks of the MKTD1 kernel (MK + Tarski presentation, Hilbert/Bernays rules, `ThmWithoutPrf` draft, `PreChar.ML`), moved here on 2026-12-05 (#8188); checked by `tests/test_commented_blocks_audit.py` |

The live MKTD1 kernel is `program/newchecker/`; the MKTD2 kernel is `program/dependent_*.ML`.
