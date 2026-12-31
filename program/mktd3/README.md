# MKTD3

The dependent-type system over MK with global choice and Tarski's axiom; defined in
`../../FACTBOOK.md` sections 1 and 13.

- `pedestal/`: the trusted base; its files and their load order are in `../../FACTBOOK.md`, section 13 (invariants in `dependent_typechecker.ML.dev.md`).
- `theories/`: the library, written in `.mktd3` files (`library.mktd3`, `pedestal_term_reader.ML.dev.md`; repeated patterns: `nbg_repetitions.ML`), and the
  writers of theory files (`.obt`).
- `library/`: `library_base.ML` (constants, postulates, proof search) and `verified_theorems.ML`, which
  reads the records from `theories/library.mktd3`; `nbg_*.mktd3`: proof expressions about classes, no entries of the
  library, each file using the one before it, from `nbg_basic.mktd3` to `nbg_ordinals.mktd3`; `nbg_*.ML`: the same proofs in SML,
  used by the tests of `surface/`, and two programs on quotation, `nbg_quat_*.ML`.
- `surface/`: proof expressions, the reader of their notation and their translator to pedestal terms (untrusted).
- `mktd3_proof_words.ML`: the export of the library to the checker written as a theory file (`../obt/checkers/mktd3_checker.obt.dev.md`).
- `odl/`, `compiler/`: the ODL bootstrap and its compiler (kept and tested, no new features;
  `../../docs/reference/bootstrap/BOOTSTRAP.md`).
- `site/`: the export of the MKTD3 pages, which `../obt/site/mktd3_pages.ML` prints from `MKTD3.obt`, and the rendering of terms for the MKTD2 pages; `examples/`: `.mktd3` programs.
- Check: `bash tools/check_selected.sh --mktd3 NAME...`.
- May load: `shared/`, `mktd2/`.
