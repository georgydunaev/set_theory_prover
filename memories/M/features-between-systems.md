---
name: Features that only some systems have
description: Proposal of 2026-12-30 what to carry over between systems; read first
---
- Asked by Morty 2026-12-30. The proposal was not approved yet when this was noted, and nothing was built.
- Proposed order: 1. step-by-step proofs (take, assume, have, obtain, show) in .obt, written out by tools/theory_notation.py, with <= and < in calc; trial file functional_analysis/baire.obt. 2. "Axioms used" on the pages of NBGT and the theory-file systems (NBGTTheorems axioms_of and ObtLabels originFaults compute them already), later BASE and MKTDS (need a recorder). 3. Examples for the definitions of Analysis and Differential Geometry. 4. All of BASE checked in Rocq (now 5 theorems).
- Tried by hand only: the written-out form of obtain and have passes the type checker (exists_elim with (x. h. ...), and ((fn (k : A) => ...) proof)).
- Not worth it: library-by-library checks for MKTD3 (the whole check takes 7 s; but Morty said later that such limits are debatable, see [MEMORY.md](MEMORY.md)); lists of formulas in NBGT and BASE, a file format for BASE (decided against in decisions.txt).
