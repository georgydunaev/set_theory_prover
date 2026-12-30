# PLAN 14: many small libraries

Operator, 2026-12-30: "not a few of bigger libraries, but many of smaller libraries". The rules for a library and its
`use` lines are in `PROJECT.dev.md`, "Libraries"; the reasons are in the decision `systems/libraries`. This plan says what is cut, in which
order, and how a cut is checked.

## What was measured (2026-12-30)

`python3 tools/library_uses.py SYSTEM` loads all libraries once and writes down which declaration of which file each one takes.

| | MKTD1A | MKTDS |
|---|---|---|
| Libraries | 115 | 92 |
| Seconds to load them all, without the pedestal | about 105 | about 295 |
| Seconds that are checked again after a change of one library, mean | 56 | see step 3 |

- The `use` lines are already as short as they can be with the present files. Only cutting files can make them shorter.
- `universe_definitions.ML` (325 KB, 285 declarations) is the main case. 101 of the 115 libraries load it, and most of
  them take between one and five theorems from it. It also holds formulas for the index that no library uses.
- Two files make this worse. `mktd1_reader.ML` lists theorems of `universe_definitions.ML` by hand, so every `.mktd1` file depends on
  all of it. `foundations.ML` begins with 1,700 lines of declarations, and a change there makes every library run again.
- Cutting does not remove real dependencies: a change at the bottom, for example in `eq_subst.ML`, still reaches nearly everything.

## Where to cut

1. A library has one subject, and its name says it: `binary_intersection.ML`, not `lemmas_2.ML`.
2. Cut where few names cross. What crosses is a named theorem or a shared structure, never a copy of a proof.
3. A slow library (more than about ten seconds) is cut into parts that do not use each other where the proofs allow it.
4. Formulas for the index go to a library that no other library uses.
5. Names of theorems, definitions and entries stay. Comments move with what they explain.

## Steps, each merged on its own

1. Done: MKTD1A, `universe_definitions.ML` is 43 libraries by subject. The reader finds theorems by the name under which their library cites them,
   not by a list.
2. Done: MKTD1A, the declarations at the beginning of `foundations.ML` were formulas for the index; they are five libraries that no proof uses
   (`propositional_formulas.ML` to `example_derivations.ML`), so a change there checks nothing else again. The slowest libraries `syntax_code_axioms.ML`,
   `syntax_code_relations.ML`, `syntax_substitution_unique.ML` and `m_type_corecursion.ML` are 17. The largest that is left takes 13 s.
3. MKTDS, the slowest libraries first: `mktds_truth_tables.ML` (34 s), `mktds_layer_programs.ML` (24 s), `mktds_extension_conditions.ML` (19 s),
   then those near 10 to 15 s that many others use: `mktds_arithmetic_sets.ML`, `mktds_side_conditions.ML`.
4. The theory files in `texts/`, slowest first. Done: `texts/differential_geometry/trigonometry.obt` (883 KB) is eight files.

## How a cut is checked

- `tools/library_uses.py` lets each library see only the names of the libraries that it uses, so a forgotten `use` fails there.
- All statements before and after the cut are written out and compared. They must be the same.
- `tools/libraries.py check SYSTEM` checks the new libraries and those that use them, and `tools/verify_pedestals.sh --changed` runs before the merge.
