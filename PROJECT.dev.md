# Guide to set_theory_prover

One page for everybody who works here, people and AI agents. It says where things are; the details are behind the links.
Keep it to one page: what is new belongs into the file that the table at the end names.

## What is where

| Folder | Contents |
|---|---|
| `program/` | the provers in Standard ML, one folder for each system; which folder may load which: `program/README.md` |
| `texts/` | mathematics written as theory files (`.obt`): analysis, geometry, set theory |
| `tests/` | tests; `tests/sml_slices/` are those written in SML |
| `tools/` | programs that check, generate and publish: `docs/reference/COMMANDS.md` |
| `docs/` | `decided/`: decisions. `want/`: rules, requirements and plans. `explain/`: papers and tutorials. `reference/`: syntaxes, rules, models, glossary. `generated/`: reports, never edited by hand |
| `examples/`, `formal/`, `external/` | examples; aids in Lean and Rocq; texts of others, kept as received |
| `memories/` | notes of the two Claude projects |

The book is in the repository `foundations`, the website in `obeliskproofassistant.github.io`. Put both beside this folder.

Each system has its own language of proofs, and they stay separate: `.mktd1`, `.mktd3`, `.mktds`, `.obt`, and Standard ML for NBGT and BASE.
Two folder names mislead: `program/mktd1/` holds MKTD1A, and `program/mktd1b/` the pages of another system, MKTD1B.

## What must be trusted

A proof counts because a **pedestal** accepts it, the small trusted part of a system. Everything else may be wrong without making a false theorem.

| System | Pedestal |
|---|---|
| NBGT, BASE, MKTDS | `program/nbgt/nbgt_pedestal.ML`, `program/base/base_pedestal.ML`, `program/mktds/mktds_pedestal.ML` |
| MKTD1A | `program/mktd1/pedestal/` |
| MKTD3, and MKTD2 with it | `program/mktd3/pedestal/`; for MKTD2 also `program/mktd2/mktd2_classification.ML` |
| theory files (`.obt`), with all systems that have no pedestal | the type checker `program/obt/obt_type_checker.ML`, and the rules and axioms that the file declares |

Besides these, one trusts Poly/ML, the few files of `program/shared/libs/` that a pedestal loads, and, for what a statement says, the program that reads or prints it.
What each system is: `FACTBOOK.md`.

## The five commands

| To | Command |
|---|---|
| check one file | `./obelisk check FILE` |
| check what you changed; it chooses the checks and says what it left out | `./obelisk check` (`--list`: only say which) |
| check single theorems of MKTD1A or MKTD3 | `bash tools/check_selected.sh --mktd1 NAME...` or `--mktd3 NAME...` |
| check a change of a pedestal or library before its merge; `./obelisk check` does it too, where the gate has a memory | `bash tools/verify_pedestals.sh --changed` |
| look at the pages of one system | `bash tools/export_site.sh --only SYSTEM` |

They need Poly/ML (`apt-get install -y polyml libpolyml-dev strace`). Run one large Poly/ML job at a time. All other commands: `docs/reference/COMMANDS.md`.

## Rules

- **Before you change a file**, read the `.dev.md` file beside it, if there is one.
- **Push first, check afterwards**, and check only what the change needs. Complete runs belong to the run every two weeks: `docs/reference/CHECKS_AND_RUNS.md`, "What runs again".
- **Do not commit generated pages**; only the site run does. The website is committed in its own repository.
- **Write portable Standard ML.** Characters come by name from `program/shared/libs/`, HTML tags from `program/shared/html/htmltags.ML`.
- **Explain a choice that is not obvious** in a `[WHY]` comment, once, and link to it from elsewhere. Delete commented-out code; git keeps it.
- **In a trusted core, say how a claim is known** where a reader would doubt it: `[HOW I KNOW]`, then the file and a quoted name or phrase in it, or "Not checked". Only a few; a test or theorem is better. `tests/test_how_i_know.py` looks the names up.
- **Do not join two things into one** (tools, libraries, formats, systems) without asking the operator (2026-12-30).

## Where to read and write what

| Subject | File |
|---|---|
| what the entities are | `FACTBOOK.md` |
| signs in LaTeX, Unicode and ASCII | `NOTATION.txt` |
| how formulas and texts are displayed | `docs/want/PRESENTATION_RULES.md` |
| words, for readers | `docs/reference/glossary.txt` |
| decisions with their reasons | `docs/decided/decisions.txt`; on the way of working: `docs/decided/how_we_work.md` |
| **the state of the work**: who does what, open plans, open points | `docs/want/STATE.md` |
| aims | `GOALS.txt`, in detail `GOALS_DETAILED.txt` |
| **a new command or tool** | `docs/reference/COMMANDS.md` |
| tests, the gate, the site run, the remotes | `docs/reference/CHECKS_AND_RUNS.md` |
| libraries and their `use` lines | `docs/reference/LIBRARIES.md` |
| boundaries between folders, names of files | `program/README.md` |
| how one file works inside | the `.dev.md` file beside it |
| plans | open ones in `docs/want/plans/`, finished ones in its folder `archive/`; self-hosting: `docs/want/SELF_HOSTING_PLAN.md` |
| the ODL bootstrap | `docs/reference/bootstrap/`: `BOOTSTRAP.md` (walkthrough), `BOOTSTRAP_CORRECTNESS.md` (what the pilot claims), `COMPUTATION_CONTRACT.md` (observable computation and failures) |
