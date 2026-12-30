---
name: No shared names of rules and symbols
description: Naming rule for rules, axioms, theorems; read before adding any entry
---
- Morty, 2026-12-30: no rule and no axiom has the name of a symbol, in any system; an axiom is a kind of rule without premises. Done in PR 281; decision `systems/rule-and-symbol-names` in docs/decided/decisions.txt.
- Names: axioms and theorems say what they claim (`union_set`, not `union`). Rules of .obt files are shown as symbol plus section: `eq_formation`, `eq_refl_introduction`, `eq_rect_elimination`. An assumed constant that is no statement (Lean's `choice`) is a `Const`; its axiom entry is `choice_typing`.
- Checked by: `EntryNames.check` (program/shared/libs/entry_names.ML; at load of MKTDS, at page export of the small systems, in the NBGT and BASE tests) and tests/test_shared_names.py (MKTD1A, MKTD3, texts; in the gate). `X_model.obt` files are exempt.
- The site shows the new names after its next run.
