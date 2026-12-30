---
name: Libraries with a "use" line
description: How libraries name what they use, and partial checks; read before adding one
---
- 2026-12-29, Morty: many smaller libraries instead of big ones; each names at its beginning, with `use`, the libraries it needs. No library uses itself, no circles, unchanged ones are not compiled again, and a library used by two others is checked once (diamond). What was called "outlines" is the base of each system's standard library.
- Built in PR 241 (MKTDS) and PR 250 (MKTD1A). Rules: PROJECT.dev.md, "Libraries"; decision systems/libraries.
- After a change run `python3 tools/libraries.py check mktds` (or `mktd1`); it keeps Poly/ML states in build/libraries, so do not build states by hand any more. One new library: its `use` lines, plus a line in mktds_all.ML or foundations.ML.
- MKTDS: about 4 to 5 minutes when all changed (gate, 2026-12-30: 259 to 316 s), about 15 s after a small change. MKTD1A: gate step 6 about 190 s when all changed, 44 s after a small change. Changing tools/libraries.py or shared files makes everything run again.
- A new proof of an unchanged theorem: users are not re-checked for `.mktd1` files (they give statements only), but are for SML files (they give functions, so skipping is not sound). So translating to .mktd1 (#21) also makes checks faster.
- 2026-12-29, Morty: polish and deduplicate the code, make it reusable. Rule now in PROJECT.dev.md, "Libraries": a step that a second library needs moves to a shared structure (MKTDSSteps, SeqKit.Steps, ...), no copies. Done for MKTDS and MKTD1A (PR 256, 258 and the one after). To prove that nothing changed: write all statements with `libraries.py run SYSTEM FILE.ML` on main and on the branch, compare sorted; only numbers in generated names (dg123) may differ. BASE and NBGT repeat each other's rules on purpose: each pedestal stands alone.
- 2026-12-30, Morty: "not a few of bigger libraries, but many of smaller libraries". Plan and state: docs/want/plans/archive/PLAN_14_SMALL_LIBRARIES.md (PR 279 and 283, both merged). MKTD1A 115 to 175 libraries (universe_definitions.ML, syntax_code_axioms.ML, syntax_code_relations.ML are gone; foundations.ML is only the list), MKTDS 100 to 114 (117 files by `libraries.py list` on 2026-12-30), seven large texts/differential_geometry files are 23.
- `python3 tools/library_uses.py SYSTEM [--graph FILE]` (2 min MKTD1A, 4 min MKTDS) shows missing and useless `use` lines, and seconds of each declaration. In MKTDS single theorems take up to 20 s; only faster proofs help there, not more cuts.
- For the .mktd1 reader, an SML library cites its theorem with `DefGen.cite_as name th`; there is no list in mktd1_reader.ML any more.
- MKTD3 theory files have `use` lines but are still checked together.
