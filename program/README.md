# program/: the SML sources, one folder per system

Every Poly/ML load runs with `program/` as the current directory, so `use` paths are relative to
it (`use "mktd3/pedestal/dependent_syntax.ML"`). What each system *is* is defined in `../FACTBOOK.md`;
how to build and test is in `../PROJECT.dev.md`.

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
