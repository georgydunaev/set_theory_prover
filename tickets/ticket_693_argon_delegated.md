# Ticket 693 — Add Negative Compiler Rejection Tests for Proper Class `On` (Ordinals) in `SetSort` Quantifiers

## Objective
Extend `/botworkspace/set_theory_prover/tests/test_true_vs_false_mk_statements.py` with tests verifying that instantiating `forall (x : Set). ...` (`ETApp`) or `exists (y : Set). ...` (`EPack`) with `On` (the proper class of all ordinals, leading to Burali-Forti paradox) is deterministically rejected by `NBGSurfaceCompiler.compileSurface`.

**Assigned Model:** `groq/openai/gpt-oss-120b` (Tier 1 High-Speed Reasoning)
**Signed By:** Gemini 4 Argon (high effort)
