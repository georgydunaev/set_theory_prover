# program/: the SML sources, one folder per system

Every Poly/ML load runs with `program/` as the current directory, so `use` paths are relative to
it (`use "mktd3/kernel/dependent_syntax.ML"`). What each system *is* is defined in `../FACTBOOK.md`;
how to build and test is in `../PROJECT.dev.md`.

```
shared/libs/   glyph names, notation roles, system names, helpers   (no system code)
shared/html/   HTML tags, page frame, export frame, outline reader  (no system code)
obt/           the type checker of theory files (.obt), independent of every system; std/: the standard library; zfct.obt;
               rocq.obt; lean3.obt; lean4.obt; hott.obt; antt.obt; hiobtt.obt; cuagda.obt;
               isabelle.obt; metamath.obt
nbgt/          NBGT: kernel, theorems, site/
mktds/         MKTDS: kernel, theorem schemes, proofs of side conditions, site/; loads proofs of base/
base/          BASE: kernel, theorems, site/
zfct/          ZFCT: site/ (its axioms and theorems: obt/zfct.obt; no kernel)
rocq/          ROCQ: site/ (its rules and theorems: obt/rocq.obt; no kernel)
lean3/ lean4/  LEAN3 and LEAN4: site/ (their rules and theorems: obt/lean3.obt, obt/lean4.obt; no kernel)
hott/          HoTT: site/ (its rules, axiom and theorems: obt/hott.obt; no kernel)
antt/          AnTT: site/ (its rules and theorems: obt/antt.obt; no kernel)
hiobtt/        HiObTT: site/ (its rules and theorems: obt/hiobtt.obt; no kernel)
cuagda/        CuAgda: site/ (its rules and theorems: obt/cuagda.obt; no kernel)
isabelle/      ISABELLE: site/ (its rules and theorems: obt/isabelle.obt; no kernel)
metamath/      Metamath: site/ (its rules, axioms and theorems: obt/metamath.obt; no kernel)
mktd1/         MKTD1: kernel/ (trusted base) tactics/ library/ main/ site/ outline.txt
mktd3/         MKTD3: kernel/ (trusted base) theories/ (the library) library/ (its reader) surface/ nbg/ odl/
               compiler/ site/ examples/
mktd2/         MKTD2: the classification of MKTD3 records (no kernel of its own), site/
bridge/        the MKTD1-MKTD3 bridge, its demonstrations and the MKTD3 session with the bridge
site/          exports that span systems: certificates, the SML bundle
experiments/   kept experiments, not part of the kernels or the site
all_obelisk_modules.ML   loads every module (smoke test)
```

## Layers

A file may load files of its own folder and of the folders listed here, nothing else
(`../tests/test_program_layout.py`, table `ALLOWED`):

| Folder | May also load |
|---|---|
| `shared/`, `obt/` | nothing (`obt/site/` uses `shared/`, which the generator loads before it) |
| `nbgt/`, `base/`, `mktd1/` | `shared/` |
| `mktds/` | `shared/`, `base/` (it replays the proofs of BASE) |
| `zfct/`, `rocq/`, `lean/`, `hott/`, `antt/`, `hiobtt/`, `cuagda/`, `isabelle/`, `metamath/` | `shared/`, `obt/` |
| `mktd3/` | `shared/`, `mktd2/` (its pages label MKTD2 records) |
| `mktd2/` | `shared/`, `mktd3/` |
| `bridge/` | `shared/`, `mktd1/`, `mktd3/` |
| `experiments/` | `shared/`, `mktd3/`, `obt/` |
| `site/`, `all_obelisk_modules.ML` | anything |

## Where new code goes

- A rule, axiom or judgement of a system: its `kernel/`. A theorem: its `library/` (MKTD3: `theories/`).
- Code that two systems need: `shared/` if it knows no system, otherwise `bridge/`.
- A page of one system: its `site/`; a page across systems: `site/`.
- A trusted base is exactly the `kernel/` folder (NBGT and BASE: `*_kernel.ML`).
