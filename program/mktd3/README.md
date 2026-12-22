# MKTD3

The dependent-type system over MK with global choice and Tarski's axiom; defined in
`../../FACTBOOK.md` sections 1 and 13.

- `kernel/`: the trusted base, exactly: `dependent_syntax.ML`, `dependent_eval.ML`,
  `dependent_typechecker.ML` (invariants in `dependent_typechecker.ML.dev.md`).
- `theories/`: the library, written in `.mktd3` files (`library.mktd3`, `kernel_term_reader.ML.dev.md`; repeated patterns: `nbg_repetitions.ML`), and the
  writers of theory files (`.obt`).
- `library/`: `library_base.ML` (constants, postulates, proof search) and `verified_theorems.ML`, which
  reads the records from `theories/library.mktd3`.
- `surface/`: proof expressions, the reader of their notation and their translator to kernel terms (untrusted).
- `nbg/`: a library of proof expressions written in SML (#8449 decides what stays).
- `odl/`, `compiler/`: the ODL bootstrap and its compiler (kept and tested, no new features;
  `../../docs/reference/bootstrap/BOOTSTRAP.md`).
- `site/`: the MKTD3 pages; `examples/`: `.mktd3` programs.
- Check: `bash tools/check_selected.sh --mktd3 NAME...`.
- May load: `shared/`, `mktd2/`.
