---
name: MKTD1A library work (#21)
description: How to translate SML library files to .mktd1 (#21) and what collides
---
- 2026-12-29: #12 (PR 183, 192), #29 (PR 187), #60, #63 closed. #21 goes on file by file: PR 187 (3 files), PR 198 (cardinal_successor, cardinal_cofinality). Next named: cardinal_regular.
- The other project works on the same repository and has claimed #21 (also #12 and #29, now closed). The same part was done twice on 2026-12-29. #111, which it did first, is finished (PR 267). Before each part, read the board, issue [#291](https://github.com/georgydunaev/set_theory_prover/issues/291), fetch main and read the newest commits and pull requests.
- Translating a file: git rm the SML file; put readTheoryIfNeeded in foundations.ML; later SML files cite `Mktd1Reader.theorem "NAME"` and `PedestalDefinitions.lookup_cert "def_X"`; SML term builders move to a kit such as CardinalKit; add the old size to DELETED_SML in tools/mktd1_source_sizes.py and run it; add the statements to RECORDED in tests/test_mktd1_reader.py.
- Since PR 250 every library file, .mktd1 too, begins with `use "mktd1/..."` lines for what it needs; see [libraries.md](libraries.md).
- A bound variable must have the name that the unfolded definition uses (the error of the reader shows both formulas). Write (F)(x) when F is an abbreviation. "(exists a b." in parentheses is not expanded: write exists a. exists b.
- The gate (`--changed`) does not run the page export nor tests/test_mktd1_reader.py. Run `heap_debug.sh save` and `gen`, then that test (seconds after the save).
- A lemma must not be named lem_X_membership or lem_X_congruence for a definition X: def_generators_apply.ML generates those names, and only the page export notices the clash.
- If test_readme_lists_every_published_file fails, the local clone of the site repository is old: update it.
