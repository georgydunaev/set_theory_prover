# archive/

Code that is no longer loaded by either kernel, the library, the generators or the test suite.
It is kept for reference and is not maintained: paths inside these files may be stale.

| Path | What it is |
|---|---|
| `approaches/` | alternative prototype implementations (lambda-calculus strings, early checker prototype, classic checker, foundations approach), formerly `program/approaches/` |
| `DEPRECATED/` | discontinued versions of the checker (e.g. the higher-order newchecker), formerly `program/DEPRECATED/` |
| `tests/` | Python tests that exercised only the code above (`test_curated_tickets.py`, `test_multi_approach_subprojects.py`, `test_andr_tactic.py`) |

The live MKTD1 kernel is `program/newchecker/`; the MKTD2 kernel is `program/dependent_*.ML`.
