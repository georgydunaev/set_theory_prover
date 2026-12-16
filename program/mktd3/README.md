# MKTD3

The dependent-type system over MK + Tarski (called MKTD2 until 2026-12-09); defined in
`../../FACTBOOK.md` sections 1 and 13.

- `kernel/`: the trusted base, exactly: `dependent_syntax.ML`, `dependent_eval.ML`,
  `dependent_typechecker.ML` (invariants in `dependent_typechecker.ML.dev.md`).
- `library/`: the records; `verified_theorems.ML` loads `library_*.ML` (list
  `mktd3LibraryParts`) and checks every record at load time.
- `nbg/`: the NBG surface language and its compiler into MKTD3 (untrusted front end).
- `odl/`, `compiler/`: the ODL bootstrap and its compiler (kept, paused;
  `../../docs/reference/bootstrap/BOOTSTRAP.md`).
- `site/`: the MKTD3 pages; `outline.txt`: their outline; `examples/`: `.nbg` programs.
- `assistant.ML`: a session with kernel, library, `.nbg` front end and bridge.
- Check: `bash tools/check_selected.sh --mktd3 NAME...`.
- May load: `shared/`, `mktd2/`.
