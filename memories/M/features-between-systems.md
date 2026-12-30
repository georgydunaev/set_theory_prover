---
name: Features that only some systems have
description: What to carry over between systems, what is built, what is next; read first
---
- Asked by Morty 2026-12-30, who left the choices to Claude ("you can do it however you like").
- Done, PR 290 (merged 2026-12-30): 1. proofs in named steps in .obt (take, assume, have, obtain, let, show; calc with <= and <), written out by tools/theory_notation.py; baire.obt converted; decision mktd3/proof-steps. 2. Row "Axioms used" for NBGT, ZFCT, Metamath, ISABELLE, LEAN4, HoTT, DIHoTT; decision systems/axioms-used. On the site after the next site run.
- In work 2026-12-30: "Axioms used" for BASE and MKTDS (needs a recorder; mktds_base_recorder.ML in program/mktds records every BasePedestal step, but base/ may not load mktds/, so it would move); explanations and examples for the definitions of Analysis (texts/common, numbers, topology, analysis; branch claude/project-thread-lgb9yk).
- Not started: examples for Differential Geometry; all of BASE checked in Rocq (now 5 theorems); other long proofs into steps.
- Fast check after a change of theory_notation.py: compare the written-out text (Files.closure and .texts of tools/theory_files.py) of all theory files before and after; only files that differ need a check.
- Not worth it: library-by-library checks for MKTD3 (the whole check takes 7 s; but Morty said later that such limits are debatable, see [MEMORY.md](MEMORY.md)); lists of formulas in NBGT and BASE, a file format for BASE (decided against in decisions.txt).
