# BASE

MK with global choice and Tarski's axiom, stated with metavariables; defined in `../../FACTBOOK.md` section 1.

- Trusted base: `base_pedestal.ML` (invariants in `base_pedestal.ML.dev.md`).
- Theorems as text: `theories/*.base`, read by `base_reader.ML` (`base_reader.ML.dev.md`); `base_files.ML` lists them for the pages.
- Derived rules, proof search, and the theorems that a program computes (`base_inference.ML`): the other `base_*.ML`; check of all theorems in Rocq: `base_rocq.ML.dev.md`;
  pages: `site/`.
- Check: `python3 tests/test_base_pedestal.py` (from the repository root).
- May load: `shared/`.
