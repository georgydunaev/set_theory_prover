# program/: the SML sources, one folder per system

Every Poly/ML load runs with `program/` as the current directory, so `use` paths are relative to
it (`use "mktd3/pedestal/dependent_syntax.ML"`). What each system *is* is defined in `../FACTBOOK.md`;
how to build and test is in `../docs/reference/COMMANDS.md`.

```
shared/libs/   glyph names, notation roles, system names, helpers   (no system code)
shared/html/   HTML tags, page frame, export frame, outline reader  (no system code)
obt/           the type checker of theory files (.obt), independent of every system; std/: the standard library; zfct.obt;
               rocq.obt; lean3.obt; lean4.obt; hott.obt; dihott.obt; antt.obt; hiobtt.obt; cuagda.obt; simplextt.obt;
               isabelle.obt; metamath.obt; categories/: the input and output of tools/theory_factory.py
nbgt/          NBGT: pedestal, theorems, site/
mktds/         MKTDS: pedestal, theorem schemes, proofs of side conditions, site/; loads proofs of base/
base/          BASE: pedestal, theorems, site/
zfct/          ZFCT: site/ (its axioms and theorems: obt/zfct.obt; no pedestal)
rocq/          ROCQ: site/ (its rules and theorems: obt/rocq.obt; no pedestal)
lean3/ lean4/  LEAN3 and LEAN4: site/ (their rules and theorems: obt/lean3.obt, obt/lean4.obt; no pedestal)
hott/          HoTT: site/ (its rules, axiom and theorems: obt/hott.obt; no pedestal)
dihott/         DIHoTT: site/ (its rules, axioms and theorems: obt/dihott.obt, which uses obt/hott.obt; no pedestal)
antt/          AnTT: site/ (its rules and theorems: obt/antt.obt; no pedestal)
mktd1b/        MKTD1B, a second form of the class theory of MKTD1A: site/ (its rules and theorems: obt/mktd1b.obt; no pedestal)
hiobtt/        HiObTT: site/ (its rules and theorems: obt/hiobtt.obt; no pedestal)
cuagda/        CuAgda: site/ (its rules and theorems: obt/cuagda.obt; no pedestal)
simplextt/     SimplexTT: site/ (its rules and theorems: obt/simplextt.obt, which uses obt/categories/; no pedestal)
isabelle/      ISABELLE: site/ (its rules and theorems: obt/isabelle.obt; no pedestal)
metamath/      Metamath: site/ (its rules, axioms and theorems: obt/metamath.obt; no pedestal)
mktd1/         MKTD1A: pedestal/ (trusted base) tactics/ library/ main/ site/ outline.txt
mktd3/         MKTD3: pedestal/ (trusted base) theories/ (the library) library/ (its reader, nbg_*.ML) surface/ odl/
               compiler/ site/ examples/
mktd2/         MKTD2: the classification of MKTD3 records (no pedestal of its own), site/
bridge/        the MKTD3 session, its proof programs and the translator of their statements to the notation of MKTD1A
site/          exports that span systems: certificates, the SML bundle
experiments/   kept experiments, not part of the pedestals or the site
all_obelisk_modules.ML   loads every module (smoke test)
```

## Layers

A file may load files of its own folder and of the folders listed here, nothing else
(`../tests/test_program_layout.py`, table `ALLOWED`):

| Folder | May also load |
|---|---|
| `shared/`, `obt/` | nothing (`obt/site/` uses `shared/`, which the generator loads before it) |
| `nbgt/`, `base/`, `mktd1/` | `shared/` |
| `mktd1b/` | `shared/`, `obt/` |
| `mktds/` | `shared/`, `base/` (it replays the proofs of BASE) |
| `zfct/`, `rocq/`, `lean3/`, `lean4/`, `hott/`, `dihott/`, `antt/`, `hiobtt/`, `cuagda/`, `simplextt/`, `isabelle/`, `metamath/` | `shared/`, `obt/` |
| `mktd3/` | `shared/`, `mktd2/` (the labels of `MKTD3.obt` name the MKTD2 records), `obt/` (its pages are read from `MKTD3.obt`) |
| `mktd2/` | `shared/`, `mktd3/` |
| `bridge/` | `shared/`, `mktd3/` |
| `experiments/` | `shared/`, `mktd3/`, `obt/` |
| `site/`, `all_obelisk_modules.ML` | anything |

## Where new code goes

- A rule, axiom or judgement of a system: its `pedestal/`. A theorem: its `library/` (MKTD3: `theories/`).
- Code that two systems need: `shared/` if it knows no system, otherwise `bridge/`.
- A page of one system: its `site/`; a page across systems: `site/`.
- A trusted base is exactly the `pedestal/` folder (NBGT and BASE: `*_pedestal.ML`).

## Boundaries and names

Paths in this section begin at the root of the repository. An experiment that only reports, outside every gate: `tests/experiments/monad_laws.ML` (is substitution a monad?).
Each pedestal stands alone (`tests/test_pedestals_decoupled.py`).

- **MKTD1A trusted base:** everything in `program/mktd1/pedestal/`. `Thm` is abstract
  (`structure ThmWithPrf :> THM_PEDESTAL`). A new inference rule means a new `Prf_p` constructor, a
  case in `derive`/`check`, and an entry in `signature THM_PEDESTAL`.
- **MKTD1A library:** `program/mktd1/library/`. Theorems are built only through pedestal rules. An index
  entry (`mktd1/library/entries.ML`) holds a formula; the proof that backs it is linked in
  `mktd1/site/mktd1_entry_data.ML` (`lookup_thm_pedestal_witness`).
- **MKTD3 trusted base:** the files of `program/mktd3/pedestal/` (listed in `FACTBOOK.md`, section 13;
  invariants in `dependent_typechecker.ML.dev.md`). The library is written in `program/mktd3/theories/*.mktd3` (`library.mktd3` reaches all of them);
  `program/mktd3/library/verified_theorems.ML` reads it, and `tools/verify_pedestals.sh` checks every record.
- **MKTD3 front end:** `program/mktd3/surface/proof_expression_to_pedestal.ML` shares proof elaboration
  between the CLI and `program/bridge/assistant.ML`.
  It is untrusted: both the translated statement and its proof must pass
  `DependentTypeChecker`. Surface extraction retains resolved aliases, the
  declared formula and the theory level of each declaration. Unsupported
  constructs fail; the CLI index is not a certification report.
- **Reference calculi:** the articles in `docs/reference/syntaxes/`, `docs/reference/rules/` and `docs/reference/models/` specify the syntax, derivation rules and semantic models of ZFCT, NBGT, MKTD1A, MKTD2, MKTD3, BASE, ROCQ, LEAN3, LEAN4, ISABELLE and Metamath, and the rules of HoTT, DIHoTT, AnTT, HiObTT, CuAgda and SimplexTT
  (with a list of where the code departs). `formal/lean/` is an optional development aid for
  checking ideas in those articles; it is not part of them and not a project goal.
- **Generators** read the libraries and write HTML, JSON and text only. They must not define
  mathematics. One per system: `MKTD1A_html_generator.ML` (its parts are `mktd1_*.ML`), `MKTD2_html_generator.ML`;
  the systems with a theory file, MKTD3 among them, share `program/obt/site/type_theory_pages.ML` (decision `mktd3/two-stages`). Each is started by
  `export_MKTDn.ML` and published by `tools/publish_pages.py` (owner `MKTDn`).
- **Names** (operator, 2026-12-09): a file that belongs to one system has the system as a prefix,
  never a postfix (`MKTD1A_outline.html`, `MKTD3_library.json`, `MKTD2_html_generator.ML`); the
  prefixed names are built in `program/shared/html/html_common.ML` (`system_file`). On the site a top page
  is stored under its full name (`MKTD1A/MKTD1A_outline.html`) and published under a short name
  that is a relative symlink next to it (`MKTD1A/outline.html`); links use the short names.
- **Every file in `program/`**: role (pedestal, library, front end, generator, tool, experiment) and
  what loads it are in `docs/generated/PROGRAM_FILES.md`, generated by `python3 tools/program_inventory.py`
  (roles in its `ROLES` table; `--check` fails if a file has no role or nothing loads it).
  Experiments (kept, not part of the pedestals or the site) live in `program/experiments/`; paths
  stay relative to `program/` (`use "experiments/lcf.ML"`).
- Sidecars: `program/mktd1/pedestal/06_definitions.ML.dev.md`, `program/mktd3/pedestal/dependent_typechecker.ML.dev.md`,
  `program/mktd1/pedestal/typetheory.ML.dev.md`, `program/mktd3/surface/proof_expressions.ML.dev.md`,
  `program/mktd1/library/library.dev.md`.
