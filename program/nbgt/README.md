# NBGT

NBG with Tarski's axiom, predicative; defined in `../../FACTBOOK.md` section 1.

- Trusted base: `nbgt_pedestal.ML` (invariants in `nbgt_pedestal.ML.dev.md`).
- Theorems: `theorems.nbgt`, read by `nbgt_reader.ML` (`nbgt_reader.ML.dev.md`) for `nbgt_theorems.ML`; derived rules: `nbgt_deduction.ML`; display: `nbgt_print.ML`; pages: `site/`.
- `nbgt_proof_words.ML`: the export of the proofs to the checker written as a theory file (`../obt/checkers/nbgt_checker.obt.dev.md`).
- Check: `python3 tests/test_nbgt_pedestal.py` (from the repository root).
- May load: `shared/`.
