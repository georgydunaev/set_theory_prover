# PROJECT.dev.md: set_theory_prover

Workspace rules are in `/botworkspace/AGENTS.md`, definitions in `FACTBOOK.md`, display rules in
`docs/PRESENTATION_RULES.md`. This file covers only commands and module boundaries here.

## Commands

All commands run from `/botworkspace/set_theory_prover` unless stated otherwise. Do not run two
large Poly/ML jobs at once (4 GiB container limit).

| Task | Command | Time |
|---|---|---|
| Quick gate before committing kernel or library changes | `bash tools/verify_kernels.sh` | ~1 min |
| Full MKTD1 load (every entry and proof) | `bash tools/verify_kernels.sh --full`, or `cd program && poly -q --maxheap 3300 --use newchecker/all.ML </dev/null` | ~6-7 min, run detached |
| MKTD2 library, `.nbg` programs and bridge | `poly -q --maxheap 1500 --use variants/variant2_higher_order/higher_order_assistant.ML </dev/null` | <2 min |
| Regenerate the website (`../obeliskproofassistant.github.io/generated/`) | `cd program && poly -q --maxheap 3300 --use export_theory_db.ML </dev/null` | ~7 min, detached; do not edit sources while it runs |
| Regenerate the MKTD2 axiom footprint | `poly -q --maxheap 1500 --use tools/mktd2_axiom_footprint.ML </dev/null` | <1 min |
| Build the ideal models: Lean formalisation `formal/lean/` (fails on any warning or `sorry`) and the articles `docs/models/mktd{1,2}_model.tex`; `--publish` copies the PDFs to `../obeliskproofassistant.github.io/articles/` | `bash tools/build_models.sh [--publish]` (Lean 4.36.0 from `~/.local/opt/lean-4.36.0-linux`, official release archive) | ~1 min |
| Check website links after regeneration | `python3 ../obeliskproofassistant.github.io/tools/check_html_links.py` | <1 min |

After regenerating, commit the website repository separately.

## Module boundaries

- **MKTD1 trusted base:** `program/newchecker/00_preamble.ML` to `07_theorems.ML` and
  `program/types/typetheory.ML`. `Thm` is abstract (`structure ThmWithPrf :> THM_KERNEL`). A new
  inference rule means a new `Prf_p` constructor, a case in `derive`/`check`, and an entry in
  `signature THM_KERNEL`.
- **MKTD1 library:** `program/types/`. Theorems are built only through kernel rules. A catalogue
  entry (`types/entries.ML`) holds a formula; the proof that backs it is linked in
  `html_generator.ML` (`lookup_thm_kernel_witness`).
- **MKTD2 trusted base:** `program/dependent_syntax.ML`, `dependent_eval.ML`,
  `dependent_typechecker.ML` (invariants in `dependent_typechecker.ML.dev.md`). The library
  `program/verified_theorems.ML` checks every record at load time.
- **Ideal models:** `docs/models/*.tex` (articles) and `formal/lean/ObeliskModels/` (Lean 4, core
  library only). They describe the target design, not the SML code; each article lists where the
  code departs from the model and what the Lean files prove.
- **Generators** read the libraries and write HTML, JSON and text only. They must not define
  mathematics.
- Sidecars: `program/newchecker.ML.dev.md`, `program/dependent_typechecker.ML.dev.md`,
  `program/types/typetheory.ML.dev.md`, `program/nbg_compiler.ML.dev.md`,
  `program/types/universe_definitions.ML.dev.md`.

## SML conventions

- Portable SML'97 for Poly/ML and CakeML; non-ASCII characters in strings as `\ddd` escapes
  (details in `CAKEML_POLYML_GUIDE.md`).
- Explain every non-obvious choice in a `[WHY]` comment. Keep historical commented-out blocks in
  kernel files.
