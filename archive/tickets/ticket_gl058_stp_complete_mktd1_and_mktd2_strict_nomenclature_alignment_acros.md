# Ticket 58 - STP: Complete MKTD1-system and MKTD2 Strict Nomenclature Alignment Across SML Generators and Variant Bridge

**Project:** set_theory_prover
**Importance:** 8/10
**State:** closed
**Resolution:** Completed in commits e6952b3 and bba92f3.
**Labels:** set_theory_prover, taxonomy, mktd1, mktd2, sml-generator
**Label Justification:** Enforces Fact 14 and User Directive #19 strict MKTD1-system and MKTD2 nomenclature across remaining SML generators, variant bridge, and variant directories.

## Context and Audit Finding
Per Fact 14 (`FACTBOOK.md`) and User Directive #19, across all three levels (logical frameworks, proof assistant versions/systems/provers, and theories), ONLY the explicit `MKTD1-system` and `MKTD2` nomenclature is permitted:
1. Logical Frameworks: `MKTD1-framework`, `MKTD2-framework`
2. Proof Assistant Systems / Provers: `MKTD1-prover` / `MKTD1-system`, `MKTD2-prover` / `MKTD2-system`
3. Theories: `MKTD1-theory`, `MKTD2-theory`

Codebase audit found 15 residual informal ordinal-order labels in:
- `program/export_theory_db.ML` (line 12)
- `program/html_generator.ML` (lines 3461, 3587, 3588)
- `program/nbg_compiler.ML` (lines 44, 67)
- `program/newchecker.ML` (line 3)
- `program/symbol_pages.ML` (lines 341, 1665)
- `program/variant_bridge.ML` (lines 34, 72, 109, 138, including constructor `Variant1_FirstOrder`)
- `variants/` directory naming (`variants/variant1_MKTD1` vs `variants/variant2_higher_order`)

## Deliverables
1. Replace all remaining informal ordinal-order labels in the `.ML` files above with precise `MKTD1-framework`, `MKTD1-system`, `MKTD1-prover`, `MKTD1-theory` and `MKTD2-framework`, `MKTD2-system`, `MKTD2-prover`, `MKTD2-theory` terminology.
2. Preserve backward-compatible commented aliases only if required, without deleting historical commented ML blocks.
3. Maintain zero raw non-ASCII bytes in SML string literals for CakeML v2000+ and Poly/ML v5.7.1+ compatibility.
4. Run the SML generators to regenerate `obeliskproofassistant.github.io/generated/` cleanly without manual edits.
5. Add an automated regression test in `tests/` asserting zero prohibited informal variant labels in active `.ML` generators.
