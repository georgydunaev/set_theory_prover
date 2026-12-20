# MKTD3

The dependent-type system over MK + Tarski (called MKTD2 until 2026-12-09); defined in
`../../FACTBOOK.md` sections 1 and 13.

- `kernel/`: the trusted base, exactly: `dependent_syntax.ML`, `dependent_eval.ML`,
  `dependent_typechecker.ML` (invariants in `dependent_typechecker.ML.dev.md`).
- `theories/`: the library, written in `.mktd3` files (`library.mktd3`, `nbg_term_layer.ML.dev.md`; repeated patterns: `nbg_repetitions.ML`), and the
  writers of theory files (`.obt`).
- `library/`: `library_base.ML` (constants, postulates, proof search) and `verified_theorems.ML`, which
  reads the records from `theories/library.mktd3`.
- `nbg/`: the NBG surface language and its compiler into MKTD3 (untrusted front end).
- `odl/`, `compiler/`: the ODL bootstrap and its compiler (kept, paused;
  `../../docs/reference/bootstrap/BOOTSTRAP.md`).
- `site/`: the MKTD3 pages; `outline.txt`: their outline; `examples/`: `.mktd3` programs.
- Check: `bash tools/check_selected.sh --mktd3 NAME...`.
- May load: `shared/`, `mktd2/`.
