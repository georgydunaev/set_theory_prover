# MKTDS

Morse–Kelley class theory with Tarski's axiom and with schemes; defined in `../../FACTBOOK.md` section 1.

- Trusted base: `mktds_pedestal.ML` (invariants in `mktds_pedestal.ML.dev.md`).
- Library: `library.mktds` (read by `mktds_reader.ML`), and theorems proved in Standard ML; `mktds_theorems.ML` collects both.
- Each file is a library that names at its beginning those that it uses (`../../PROJECT.dev.md`, "Libraries"). `mktds_all.ML` loads all. Pages: `site/`; the selector proofs (from `mktds_proof_codes.ML` on) are a library with an outline of its own (decision `mktds/library`).
- Check: `python3 tools/libraries.py check mktds` (what has changed and what uses it), then `python3 tests/test_mktds_pedestal.py` (from the repository root).
- May load: `shared/`, `base/` (a source of proofs, checked again).
