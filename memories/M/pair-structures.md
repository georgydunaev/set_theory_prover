---
name: pair-structures
description: State of the ordered pair signatures; read before moving files to them
---
- Merged to main of set_theory_prover 2026-12-28: PR 67 (signatures and structures) and PR 69 (c2e6043: 20 MKTD1A library files use them, pair proofs gathered). Start at the header of program/mktd1/library/ordered_pairs.ML.
- Still open on that day: syntax_code_substitution.ML, syntax_code_sorts.ML, syntax_code_inequality.ML, to be moved with #35; with the last one, delete the two old SML names at the end of ordered_pairs.ML.
- Not planned: MKTD3 and the bridge; the trusted definitions stay in pedestal/06_definitions.ML.
- Files loaded before ordered_pairs.ML in foundations.ML cannot use the structures.
- .mktd1 files cite theorems by name, not through SML structures.
- A .mktd1 file that replaced an SML file has a size budget and a recorded lemma list in tests/test_mktd1_reader.py; that test runs only with --full.
- tests/discouraged_usage.ML gives false failures unless OBELISK_ALL_CONGRUENCE=1 is set.
