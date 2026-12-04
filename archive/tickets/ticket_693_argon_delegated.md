# Ticket 693 — Add Negative Compiler Rejection Tests for Proper Class `On` (Ordinals) in `SetSort` Quantifiers

**Status:** VERIFIED / COMPLETED
**State:** closed

## Objective
Extend `/botworkspace/set_theory_prover/tests/test_true_vs_false_mk_statements.py` with tests verifying that instantiating `forall (x : Set). ...` (`ETApp`) or `exists (y : Set). ...` (`EPack`) with `On` (the proper class of all ordinals, leading to Burali-Forti paradox) is deterministically rejected by `NBGSurfaceCompiler.compileSurface`.

## Resolution Summary
- Documented `[REJECTED #6]` (`bad_6a` and `bad_6b`) in `examples/true_and_false_mk_guide.nbg`.
- Implemented `test_14_reject_ordinal_class_on_in_set_sort_quantifiers` in `tests/test_true_vs_false_mk_statements.py`, verifying deterministic `Sort violation in ETApp` and `Sort violation in EPack` rejection when `On` is supplied to `SetSort` quantifiers.

**Assigned Model:** `groq/openai/gpt-oss-120b` (Tier 1 High-Speed Reasoning)
**Signed By:** Gemini 4 Argon (high effort)
