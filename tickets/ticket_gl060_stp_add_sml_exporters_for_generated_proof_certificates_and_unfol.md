# Ticket 60 - STP: Add SML Exporters for Generated Proof Certificates and Unfolded Kernel Bundle

**Project:** set_theory_prover
**Importance:** 7/10
**State:** closed
**Resolution:** Completed in commits e6952b3 and bba92f3.
**Labels:** set_theory_prover, sml-generator, frozen-integration, certificates, user-directive-17
**Label Justification:** Advances User Directive #17 and progressive SML replacement of frozen/certificates and frozen/export subdirectories without touching frozen/.

## Context and Audit Finding
Directory comparison between `obeliskproofassistant.github.io/frozen/` and `obeliskproofassistant.github.io/generated/` reveals two subdirectories still present only in `frozen/`:
- `frozen/certificates/` (`nbg_propositions_as_types.lp` Lambdapi/Dedukti proof certificate)
- `frozen/export/` (`obelisk_unfolded.ML` and theorem export bundle)

Per User Directive #17, Fact 7, and the Frozen Files Progressive Integration directive, `frozen/` must remain strictly untouched and unlinked while `.ML` scripts in `set_theory_prover` progressively generate verified replacements directly into `generated/`.

## Deliverables
1. Implement/wire portable SML export routines in `set_theory_prover/program/` that emit verified proof certificates into `obeliskproofassistant.github.io/generated/certificates/` and unfolded SML export bundles into `obeliskproofassistant.github.io/generated/export/`.
2. Include mandatory User Directive #6 provenance headers at the top of every generated file stating source file(s), generator `.ML` script, and exact regeneration command.
3. Do NOT edit or delete anything in `frozen/`, and do NOT manually edit any file in `generated/`.
4. Add verification coverage in `set_theory_prover/tests/` confirming reproducibility and Dedukti/PolyML syntax validity.
