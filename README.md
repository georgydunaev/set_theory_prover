# set_theory_prover (Obelisk)

Obelisk is a proof assistant for **MKTD**: Morse–Kelley class theory with Tarski–Grothendieck
universes and Dunaev tagged pairs. It is written in Standard ML (Poly/ML, kept portable to
CakeML). The project website, generated from this repository, is
<https://obeliskproofassistant.github.io>.

What the project aims at, and how to tell whether each aim is reached: `GOALS.txt` (in
general) and `GOALS_DETAILED.txt` (in detail).

MKTD is developed in two formal systems (see `FACTBOOK.md` §1):
- **MKTD1**: a classical sequent calculus with explicit derivation trees. Kernel:
  `program/newchecker/`.
- **MKTD2**: a dependent type theory with propositions as types, made classical by postulates.
  Kernel: `program/dependent_typechecker.ML` and `program/dependent_eval.ML`.

## Verify

```bash
cd /botworkspace/set_theory_prover
bash tools/verify_kernels.sh          # about 1 minute: kernel core, MKTD2 library, regression slices
bash tools/verify_kernels.sh --full   # adds the full MKTD1 library load (about 6-7 minutes)
```

What is proved, and from which axioms, is reported only by generated output:
- `obeliskproofassistant.github.io/generated/theory_db.json`: MKTD1 entries with proof
  constructors, axioms used and definitions used.
- `docs/MKTD2_AXIOM_FOOTPRINT.txt`: which MKTD2 postulates each theorem rests on.

## Layout

| Path | Contents |
|---|---|
| `program/newchecker/` | MKTD1 kernel: syntax (`01_core_ast.ML`), substitution, rules, definition store, sealed `Thm` (`07_theorems.ML`), tactics, entry loader (`all.ML` loads everything) |
| `program/types/` | MKTD1 theory library: `typetheory.ML` (datatypes), `foundations.ML`, `universe_definitions.ML`, `def_generators*.ML`, `eq_subst.ML`, `entries.ML` (the numbered catalogue) |
| `program/dependent_*.ML`, `program/verified_theorems.ML` | MKTD2 kernel and its theorem library |
| `program/nbg_compiler.ML`, `program/nbg_surface_compiler.ML` | the `.nbg` language: a second MKTD2-style checker (not yet unified with the kernel above) |
| `program/variant_bridge.ML` | translation of statements between MKTD1 and MKTD2 |
| `program/html_generator.ML`, `symbol_pages.ML`, `nbg_html_generator.ML`, `export_theory_db.ML` | generators for the website's `generated/` directory |
| `program/` (other files) | experiments and exporters (Dedukti, TPTP, tableaux, resolution); not part of either kernel |
| `tests/sml_slices/` | SML regression slices; `tests/*.py` are Python tests around the SML code |
| `tools/` | `verify_kernels.sh`, `mktd2_axiom_footprint.ML` and helper scripts |
| `variants/` | loader entry points for MKTD1 and MKTD2 sessions |
| `docs/` | design documents (see below) |
| `archive/` | code that is no longer loaded, kept for reference |

## Documentation

- `FACTBOOK.md`: what the entities are (normative).
- `NOTATION.txt`: concrete notation in LaTeX, Unicode and ASCII (published on the website).
- `docs/PRESENTATION_RULES.md`: how the website displays formulas and symbols.
- `docs/glossary.txt`: the glossary (source of `generated/glossary.html`, built by `program/glossary_page.ML`).
- `docs/MATHEMATICAL_POINTS_OF_VIEW.md`, `docs/DECLARATION_OF_PRINCIPLES.md`: design rationale.
- `PROJECT.dev.md`: workflow and commands for contributors and agents.
- `docs/REMOVED_DOCUMENTS.md`: what was removed and how to restore it.

Issues are tracked in the local GitLab (project id 3).
