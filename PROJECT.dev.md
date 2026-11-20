# Project Development Context (`set_theory_prover`)

> **Tier 0 Global Ruleset**: Read `/botworkspace/AGENTS.md`, `/botworkspace/FACTBOOK.md`, and `CAKEML_POLYML_GUIDE.md` first. Do not duplicate global rules here.

## Co-Existing Proof Assistant Systems & Kernel Modules
1. **`MKTD1-system` (`MKTD1-prover` / `MKTD1-theory` / `MKTD1-framework`)**:
   - Core files: `program/newchecker.ML`, `program/types/typetheory.ML`, `program/types/foundations.ML`, `program/types/universe_definitions.ML`, `program/types/entries.ML`.
   - HTML & Plain-Text Generator: `program/html_generator.ML` and `program/symbol_pages.ML` (emitting `manual.html`, `manual.txt`, `output.txt`, `proofs.txt`, `symbols.html`, `symbols.txt`, `dependent_types.txt`, `metatheory.txt`).
2. **`MKTD2-system` (`MKTD2-prover` / `MKTD2-theory` / `MKTD2-framework`)**:
   - Core files: `program/nbg_compiler.ML`, `program/nbg_surface_compiler.ML`, `program/dependent_eval.ML`, `program/lcf.ML`, `program/verified_theorems.ML`.
   - HTML & Plain-Text Generator: `program/nbg_html_generator.ML` (emitting `nbg_library.html`, `nbg_library.txt`, `variant2.txt`, `nbg_library.json`).
3. **Bidirectional Bridge**: `program/variant_bridge.ML`.

## Theoretical & Epistemic Restore Points (Read on Wake-Up)
- **Vereschagin & Shen (*Languages and Calculi*, Ch. 3–4, pp. 72–168)**:
  - Summary & Formal Rules: `docs/VERESCHAGIN_SHEN_THEORETICAL_FOUNDATIONS.md` (and `/botworkspace/catalog/rules/vereschagin_shen_foundations.html`).
  - Full Book Text (Read-Only): `books/Vereschagin_N_K_-_Chast_2_Yazyki_i_ischislenia_-_2012_pages72-168.txt`.
  - Executable SML Ontology & Wire-and-Box Schema Verifier: `ai_playground/symbol_ontology.ML` and `ai_playground/test_symbol_ontology.ML`.

## Verification & Build Commands
```bash
python3 /hostramdisk/set_theory_prover/tools/unfold_obelisk_to_polyml.py
python3 /hostramdisk/set_theory_prover/tools/kernel_integrity_gate.py
```
