# MKTD3

The dependent-type system over MK + Tarski (called MKTD2 until 2026-12-09); defined in
`../../FACTBOOK.md` sections 1 and 13.

- `kernel/`: the trusted base, exactly: `dependent_syntax.ML`, `dependent_eval.ML`,
  `dependent_typechecker.ML` (invariants in `dependent_typechecker.ML.dev.md`).
- `theories/`: the library, written in `.nbg` files (`library.nbg`, `nbg_term_layer.ML.dev.md`; repeated patterns: `repetitions.ML.dev.md`), and the
  writers of theory files (`.obt`).
- `library/`: `library_base.ML` (constants, postulates, proof search) and `verified_theorems.ML`, which
  reads the records from `theories/library.nbg`.
- `nbg/`: the NBG surface language and its compiler into MKTD3 (untrusted front end).
- `odl/`, `compiler/`: the ODL bootstrap and its compiler (kept, paused;
  `../../docs/reference/bootstrap/BOOTSTRAP.md`).
- `site/`: the MKTD3 pages; `outline.txt`: their outline; `examples/`: `.nbg` programs.
- Check: `bash tools/check_selected.sh --mktd3 NAME...`.
- May load: `shared/`, `mktd2/`.
