# TKT-648: Step 0 Catalog Inspection, `.nbg` Theory Headers & 12+6 `MKTD1-system`/`MKTD2` Variants, `ifᵈₑₚ` Subscript Rendering, and Personal Symbol Reference Pages (`generated/symbols/*.html`)

- **Ticket ID**: TKT-648
- **Status**: VERIFIED / COMPLETED
- **Date**: 2026-11-05
- **Repositories**: `set_theory_prover`, `obeliskproofassistant.github.io`, `catalog`

## Summary of Requirements & Resolution

1. **Mandatory Step 0 (Visit `/botworkspace/catalog/` First)**:
   - Added Mandatory Rule 0 to `.cursorrules`, `rules.txt`, and `instructions.txt` in `set_theory_prover`, to `README.md`, `.cursorrules`, and `instructions.txt` in `obeliskproofassistant.github.io`, and to `/botworkspace/catalog/rules/index.html`.
2. **Item 12 (`.nbg` Theory Headers & 12+6 Theory/Assistant Variants — Default `MKTD1-system` & `MKTD2`)**:
   - Kept `.nbg` filenames ending in `.nbg` (`examples/nbg_verified_programs.nbg`, `examples/true_and_false_mk_guide.nbg`, `examples/nbg_advanced_theorems.nbg`, `examples/cognitive_synthesis_theorems.nbg`, `variants/variant2_higher_order/verified_proofs_of.nbg`) and added explicit top-of-file theory headers and `theory MKTD2;` declarations.
   - Added all 12 specific variants (`NBG1`, `NBGT1`, `NBGTD1`, `MK1`, `MKT1`, `MKTD1-system`; `NBG2`, `NBGT2`, `NBGTD2`, `MK2`, `MKT2`, `MKTD2`) and 6 reserved shared `*` variants (`NBG*`, `NBGT*`, `NBGTD*`, `MK*`, `MKT*`, `MKTD*`) to `program/nbg_compiler.ML`, `program/nbg_surface_compiler.ML`, and `obelisk_cli.py`, with `MKTD1-system` and `MKTD2` as the canonical defaults (`MKTD` = Morse-Kelley + Tarski + Dunaev).
3. **Item 13 (`ifᵈₑₚ` Unicode Subscript vs. `\mathsf{if}_{\mathsf{dep}}` LaTeX Rendering)**:
   - Added `sSub_a`, `sSub_d`, `sSub_e`, `sSub_p`, `sSubDep`, `sIfDep` (`"if\225\181\136\226\130\145\226\130\154"` = `ifᵈₑₚ`), `sTe` (`Tₑ`), `st1` (`t₁`), `st2` (`t₂`), `sSigma1` (`Σ₁`), and `sISigma1` (`IΣ₁`) in `program/libs/unicodedefs.ML`.
   - Updated `program/types/foundations.ML`, `program/types/entries.ML`, `program/html_generator.ML`, and `program/nbg_html_generator.ML` so Entry 3.24 renders as `ifᵈₑₚ` in Unicode mode and `\mathsf{if}_{\mathsf{dep}}` in LaTeX mode, eliminating raw `if_{dep}` across `generated/`.
4. **Item 15 (Personal Symbol Reference Pages `generated/symbols/*.html` & Fixing Unrelated Symbol Links)**:
   - Created `program/symbol_pages.ML` (invoked by `program/html_generator.ML`) generating `generated/symbols/index.html` and 27 dedicated personal symbol reference pages (`quotation.html`, `antiquotation.html`, `binder-brackets.html`, `metalevel-brackets.html`, `enc.html`, `dec.html`, `code.html`, `emb.html`, `mu-interpretation.html`, `eval.html`, `class-type.html`, `typing-colon.html`, `type-sort.html`, `prop-bool.html`, `fm-sort.html`, `stmt-sort.html`, `ctx-sort.html`, `theory-sort.html`, `prf-sort.html`, `variable-expression.html`, `hygiene-ffi-fv.html`, `substitution-let.html`, `binders.html`, `conditionals-if-dep.html`, `formula-metavariables.html`, `delimiters-brackets.html`, `variables.html`).
   - Updated `word_symbols`, `utf8_operators`, and `resolve_sym_href` in both `program/html_generator.ML` and `program/nbg_html_generator.ML` so every symbol links to its exact personal symbol page or exact `#item-X.YY` kernel entry rather than unrelated fallback theorems.
