---
name: MKTD3 kernel soundness (#206, #207, #124)
description: Which proofs of False were closed, what was tried; read before changing it
---
- #206, #207: fixed by the other project (PR 216); checked independently 2026-12-29 with variants, all refused.
- A third hole found and closed in PR 235 (merged 2026-12-29): a definition checked where K : Prop, unfolded in a hand-written context where K : LargeType 0. Now `define` records the types of the names a definition uses, and `declared` demands them in every context.
- Tests: tests/sml_slices/slice_as_mktd3_signatures.ML (under a second). Still trusted by design: rebinding the name DependentTypeChecker in a later file.
- Gate `--changed` passes since PR 235. Step 6 names the theorems whose proofs the #111 experiment released (7); they rest on the MKTD1A pedestal's rules alone, with no second derivation.
