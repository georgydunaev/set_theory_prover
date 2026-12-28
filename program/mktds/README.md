# MKTDS

Morse–Kelley class theory with Tarski's axiom and with schemes; defined in `../../FACTBOOK.md` section 1.

- Trusted base: `mktds_pedestal.ML` (invariants in `mktds_pedestal.ML.dev.md`).
- Library: `library.mktds` (read by `mktds_reader.ML`), and theorems proved in Standard ML; `mktds_theorems.ML` collects both.
- Loads everything: `mktds_all.ML`. Pages: `site/`.
- Check: `python3 tests/test_mktds_pedestal.py` (from the repository root).
- May load: `shared/`, `base/` (a source of proofs, checked again).
