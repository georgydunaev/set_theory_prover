# Libraries

(Operator, 2026-12-29; the reasons: decision `systems/libraries`.) A system has many small libraries instead of a large one. A library is a file that begins, after its first
comment, with the libraries that it needs:

```
use "mktds/mktds_proof_codes.ML";
```

- A library is loaded once, also when several others use it. It must not use itself, not even through others.
- Name what the file itself needs. What those libraries use comes with them. `tools/libraries.py` refuses a circle, and
  a structure of a library that is not used.
- A new library also gets a line in the file that loads all of them (`mktds_all.ML`, `mktd1/library/foundations.ML`), after those that it uses; one of MKTDS also a row in `ROLES` of
  `tools/program_inventory.py`.
- A proof step that a second library needs is moved to a shared structure, not copied. MKTDS: `MKTDSSteps`, `MKTDSArithmeticEquations.Numbers`, `MKTDSExtensionTuples.Words`.
  MKTD1A: `SeqKit.Steps` (its first part in `SeqKitBase`), `DefGen.SequentSteps`, `CodeDefinitions` in `syntax_code_terms.ML`.
- One library, one subject, and its name says it. Split a library that takes more than about ten seconds, or that others use only in part: each
  change then reaches less. How to cut and what is left: `docs/want/plans/archive/PLAN_14_SMALL_LIBRARIES.md`. `python3 tools/library_uses.py mktd1` (or `mktds`; minutes) shows
  what each library takes from the others and finds a missing `use`; run it after a split.
- A theorem that is a Standard ML value gets the name under which `.mktd1` files cite it in its own library: `DefGen.cite_as`.
- Formulas for the index are in `definition_formulas.ML`, which no other library uses.
- A `.mktd1` file names its libraries after `theory MKTD1A;`. The files that use it are checked again only if one of its
  statements or definitions has changed, not for a new proof.
- `tools/libraries.py` checks a changed library and all that use it, and nothing else; how it knows is in its first
  comment. A changed comment is no change. The loader is `program/shared/libs/libraries.ML`.
- The first change of a library that few others use may load all others once (MKTDS: a minute, MKTD1A: three), because a saved state
  holds libraries in one order; each further change of the same library takes seconds.

MKTD1A and MKTDS have their libraries in this form; the files of MKTD3 name theirs too, but are checked together.
