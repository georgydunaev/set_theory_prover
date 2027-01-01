# MKTDS

Morse–Kelley class theory with Tarski's axiom and with schemes; defined in `../../FACTBOOK.md` section 1.

- Trusted base: `mktds_pedestal.ML` (invariants in `mktds_pedestal.ML.dev.md`).
- Library: `.mktds` files (statements read by `mktds_syntax.ML`, proofs by `mktds_reader.ML`; `library.mktds` has the theorem schemes), and theorems proved in Standard ML; `mktds_system_theorems.ML` has those of the system, `mktds_theorems.ML` all.
- `mktds_reasons.ML`: the search behind the reason `by` in `.mktds` files.
- `mktds_coded_reasons.ML`: the search behind the reason `derived by`, for steps inside a coded theory.
- `mktds_recorder.ML`, `mktds_proof_words.ML`, `mktds_proof_parts.ML` (in parts): the export of the proofs to the checker written as a theory file (`../obt/checkers/mktds_checker.obt.dev.md`).
- Each file is a library that names at its beginning those that it uses (`../../docs/reference/LIBRARIES.md`). `mktds_all.ML` loads all. Pages: `site/`; the selector proofs (from `mktds_proof_codes.ML` on) are a library with an outline of its own (decision `mktds/library`).
- Check: `python3 tools/libraries.py check mktds` (what has changed and what uses it), then `python3 tests/test_mktds_pedestal.py` (from the repository root).
- May load: `shared/`, `base/` (a source of proofs, checked again).
