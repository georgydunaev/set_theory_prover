# PROJECT.dev.md: set_theory_prover

Workspace rules are in `/botworkspace/AGENTS.md`, definitions in `FACTBOOK.md`, display rules in
`docs/PRESENTATION_RULES.md`. This file covers only commands and module boundaries here.

## Commands

All commands run from `/botworkspace/set_theory_prover` unless stated otherwise. Do not run two
large Poly/ML jobs at once (4 GiB container limit).

| Task | Command | Time |
|---|---|---|
| Check a list of theorems, loading only what they use (development aid, no reports) | `bash tools/check_selected.sh --mktd3 NAME...` (records, definitions `In_X`/`X`) or `--mktd1 NAME...` (library theorems, `Def...` certificates, index entries) | MKTD3 seconds; MKTD1 up to the file of the last name |
| Debug the site generators without reloading the MKTD1 kernel and library (development aid, never writes `generated/`) | `bash tools/heap_debug.sh save` once per kernel/library change, then `bash tools/heap_debug.sh gen [FILE.ML...]` (output in `build/heap/gen/`) | save ~12.5 min; gen only the generators (~3 min). The detached site run exports from such a state in its own clone, saved once per library fingerprint |
| Quick gate before committing kernel or library changes | `bash tools/verify_kernels.sh` | several minutes with bootstrap proof checks |
| Full MKTD1 load (every entry and proof) | `bash tools/verify_kernels.sh --full`, or `cd program && poly -q --maxheap 3300 --use newchecker/all.ML </dev/null` | ~6-7 min, run detached |
| MKTD3 library, `.nbg` programs and bridge | `poly -q --maxheap 1500 --use variants/variant2_higher_order/higher_order_assistant.ML </dev/null` | <2 min |
| Regenerate the website (`../obeliskproofassistant.github.io/`: `MKTD1/`, `MKTD2/`, `MKTD3/` pages, `generated/` data) | `bash tools/export_site.sh [--heap STATE]`: runs `program/site/export_MKTD1.ML`, `export_MKTD3.ML`, `export_MKTD2.ML` one after the other, then the link check and the report certificate | ~16 min (MKTD1 from source; minutes from a saved heap), detached; do not edit sources while it runs |
| Regenerate the pages of one system (development; no certificate) | `bash tools/export_site.sh --only MKTD1\|MKTD2\|MKTD3` (each `program/site/MKTDn_html_generator.ML` also runs alone with `poly -q --use`) | MKTD2, MKTD3: about a minute |
| Test and regenerate without waiting: gate + export + checks in clones under `/botworkspace/testing/` reset to the latest `gitlab/main`, then commit and push the generated files | `bash tools/regen_site_detached.sh [--full]`; result: `bash tools/regen_site_detached.sh --status`; progress page `/botworkspace/testing/progress.html` (bars, steps, log; refreshes every 5 s); wait: `bash tools/regen_site_detached.sh --wait` (in the background; one waiter in total, on the newest run: runs are sequential). Order: export, checks, publish, then the gate (final status PASS or `PUBLISHED …, gate FAIL`). Each launch also starts the PDF lane `tools/publish_pdfs_detached.sh [--force]` (models and book rebuilt when their sources changed, pushed to the site in minutes; `testing/progress_pdf.html`) | returns at once; ~5-20 min in the background |
| Regenerate the evidence register (docs/EVIDENCE_REGISTER.txt, #8125) | `python3 tools/evidence_register.py` (`--check` in the gate) | <1 s |
| Regenerate the MKTD3 axiom footprint | `poly -q --maxheap 1500 --use tools/mktd3_axiom_footprint.ML </dev/null` | <1 min |
| Build the syntax, rule, model and categorical-semantics articles `docs/{syntaxes,rules,models}/*.tex`; `--publish` copies the PDFs to `../obeliskproofassistant.github.io/{syntaxes,rules,models,catmodels}/`; `--lean` also builds the Lean aid `formal/lean/` | `bash tools/build_models.sh [--publish] [--lean]` | <1 min |
| One Python test (each drives Poly/ML, run one at a time); every test is in the gate except those under "Tests outside the gate" | `python3 -m unittest tests/test_<name>.py` | seconds to ~4 min each |
| Check that the book, both sites and these docs name entries, numbers and statuses as the generated report does (run after regeneration) | `python3 tools/check_references.py` | seconds |
| Check website links after regeneration | `python3 ../obeliskproofassistant.github.io/tools/check_html_links.py` | <1 min |

After regenerating, commit the website repository separately.

Use stable theorem and definition names in prose, links, tests and model articles. Section catalogs derive their positions from `program/types/order_secN.txt`. Outline rows are numbered in reading order. A header in `docs/plain_words.txt` takes the form `@ thm_union`. In TeX, `\indexentry{thm_union}` links the name to its proof page.

**Tests outside the gate** (#8189, 2026-12-05). Every `tests/test_*.py` runs in
`tools/verify_kernels.sh` (its own step, step 5j, or step 7 in `--full`), except
`test_sml_modules.py`: it compiles slices with `polyc`, which links through `gcc`, and the worker
container has no C compiler. Agents do not change the container; the operator installs the
toolchain with `mybot/host_tasks/46-install-gcc-for-polyc-in-worker.sh` (#8190), after which the
test joins the gate.

**Do not wait for regeneration** (operator, 2026-12-03). At the end of a task, commit, push,
start `tools/regen_site_detached.sh` and finish the report; check `--status` at the start of the
next step and report a failure then. The run works only in `/botworkspace/testing/` (its own
clones of this repository, `foundations` and the site, synced through GitLab), so editing and
committing here go on meanwhile; pull to receive its generated-file commits. The only shared
thing is memory: while the run uses Poly/ML, a foreground `tools/verify_kernels.sh` refuses to
start (`testing/poly.lock`) unless the container has at least 8 GiB.

**Gate policy** (operator, 2026-12-03). No gate is required before a commit, and development
never stops for one. Commit and push each block, then start `tools/regen_site_detached.sh`
(`--full` when a library file under `program/types/` changed) and continue working: the run gates
a frozen copy of the pushed `gitlab/main` in `/botworkspace/testing/`, and only a passing run
publishes the site. Check `--status` at the next step; a failure is fixed by a follow-up commit
at once, before other work. A local gate in the working checkout is optional; do not edit sources
while one runs there. The export refuses to run unless
`build/KERNEL_PASS.json` names the current full `HEAD` and matches the source fingerprint,
with no staged, unstaged, or untracked changes in `program/`, `tests/`, `tools/`, `variants/`,
`stdlib/`, `examples/`, or the CLI entry points `obelisk` and `obelisk_cli.py`.
Commit the relevant changes first and then re-run the quick gate.
The gate removes an earlier stamp before starting and refuses to issue one if sources or HEAD
change during the run. A passing dirty run is useful for development but cannot authorize an
export. Legacy stamps must be regenerated. `python3 tools/kernel_pass.py validate` checks the
stamp without loading the libraries. The exporter rechecks it after generation; a debugging
bypass (`OBELISK_SKIP_KERNEL_GATE=1`) removes the published certificate and publishes none.
With `OBELISK_GEN_DIR`, the certificate follows that output directory; unrelated default-site
certificates are left intact.
Do not edit sources during verification or export; the endpoint fingerprints do not provide
an isolated build snapshot. To wait for a detached job, record its PID (`echo $!`) and loop on `kill -0 <pid>`; do not
use `pgrep -f "<its command line>"`, because the pattern also matches the waiting loop itself and
the loop never ends.

**Two remotes, one history** (operator, 2026-12-03). `main` is written through gitlab (this
container, the regeneration run) and through GitHub (agents on machines without gitlab
access). The host's `scripts/pushingwatchdog.sh` merges the two both ways; a real conflict
becomes a report in `GlobalTickets/`. To keep conflicts away:
- Do not commit generated outputs: `generated/` in `foundations` and in the site (this
  repository holds none). Generate them locally to look at them if you
  like, but leave them uncommitted. `tools/regen_site_detached.sh` is the only writer.
- Every clone sets the driver once (agents without gitlab, too):
  `git config merge.generated.driver true`. A merge then keeps one side of a generated file
  instead of conflicting, and the next regeneration rewrites it. (The scripts here set it
  themselves; the regeneration run's clones use `cp %B %A`, which keeps the new output.)
- Merge, do not rebase, commits that are already on the other remote (rebasing copies them
  under new ids). `scripts/workspace.sh pull` does this automatically.
- Agents without gitlab access: `git pull` from GitHub before starting and push small commits
  often, so the two sides drift apart as little as possible.

## Documentation ownership

`FACTBOOK.md` owns current definitions; `docs/syntaxes/`, `docs/rules/` and `docs/models/` own the
reference syntaxes, derivation rules and semantic models (with proposals and proof obligations). This file owns development commands, and module
`.dev.md` sidecars own implementation invariants. Preserve the existing bootstrap
documents with distinct purposes: `BOOTSTRAP.md` is the executable walkthrough,
`BOOTSTRAP_CORRECTNESS.md` states the pilot's correctness contract,
`COMPUTATION_CONTRACT.md` specifies observable computation and resource failure,
and `SELF_HOSTING_PLAN.md` is a future proposal, not an authorized feature queue.
Link to those sources rather than copy their content into other documents.

## Module boundaries

Folders of `program/` (every Poly/ML load runs with `program/` as the current directory, so `use`
paths are relative to it: `use "mktd3/dependent_eval.ML"`):

| Folder | Contents |
|---|---|
| `newchecker/`, `newchecker.ML` | MKTD1 kernel (trusted) |
| `types/` | MKTD1 library: definitions, theorems, index entries (`foundations.ML` is the load chain) |
| `mktd3/` | MKTD3 kernel (`dependent_*`), its theorem library, MKTD2 classification |
| `nbg/` | NBG surface language and compiler into MKTD3 (untrusted front end) and its libraries |
| `odl/` | ODL lexer, parser, module loader, computation (bootstrap, paused) |
| `site/` | generators and exports: HTML (`htmltags.ML`), pages of each system, certificates, Dedukti |
| `libs/` | glyph names (`unicodedefs.ML`), notation roles, system names, shared helpers |
| `outlines/` | outline order of the MKTD1 and MKTD3 pages |
| `experiments/` | kept experiments, not part of the kernels or the site |

- **MKTD1 trusted base:** `program/newchecker/00_preamble.ML` to `07_theorems.ML` and
  `program/types/typetheory.ML`. `Thm` is abstract (`structure ThmWithPrf :> THM_KERNEL`). A new
  inference rule means a new `Prf_p` constructor, a case in `derive`/`check`, and an entry in
  `signature THM_KERNEL`.
- **MKTD1 library:** `program/types/`. Theorems are built only through kernel rules. An index
  entry (`types/entries.ML`) holds a formula; the proof that backs it is linked in
  `MKTD1_html_generator.ML` (`lookup_thm_kernel_witness`).
- **MKTD3 trusted base:** `program/mktd3/dependent_syntax.ML`, `dependent_eval.ML`,
  `dependent_typechecker.ML` (invariants in `dependent_typechecker.ML.dev.md`). The library
  `program/mktd3/verified_theorems.ML` checks every record at load time.
- **MKTD3 front end:** `program/nbg/nbg_kernel_bridge.ML` shares proof elaboration
  between the CLI and `variants/variant2_higher_order/higher_order_assistant.ML`.
  It is untrusted: both the translated statement and its proof must pass
  `DependentTypeChecker`. Surface extraction retains resolved aliases, the
  declared formula and the theory level of each declaration. Unsupported
  constructs fail; the CLI index is not a certification report.
- **Reference calculi:** the articles in `docs/syntaxes/`, `docs/rules/` and `docs/models/` specify the syntax, derivation rules and semantic models of MKTD1, MKTD2 and MKTD3
  (with a list of where the code departs). `formal/lean/` is an optional development aid for
  checking ideas in those articles; it is not part of them and not a project goal.
- **Generators** read the libraries and write HTML, JSON and text only. They must not define
  mathematics. One per system: `MKTD1_html_generator.ML`, `MKTD2_html_generator.ML`,
  `MKTD3_html_generator.ML` (the last two share `dependent_html_common.ML`), each started by
  `export_MKTDn.ML` and published by `tools/publish_pages.py` (owner `MKTDn`).
- **Names** (operator, 2026-12-09): a file that belongs to one system has the system as a prefix,
  never a postfix (`MKTD1_outline.txt`, `MKTD3_library.json`, `MKTD2_html_generator.ML`); the
  prefixed names are built in `program/site/html_common.ML` (`system_file`). On the site a top page
  is stored under its full name (`MKTD1/MKTD1_outline.html`) and published under a short name
  that is a relative symlink next to it (`MKTD1/outline.html`); links use the short names.
- **Every file in `program/`**: role (kernel, library, front end, generator, tool, experiment) and
  what loads it are in `docs/PROGRAM_FILES.md`, generated by `python3 tools/program_inventory.py`
  (roles in its `ROLES` table; `--check` fails if a file has no role or nothing loads it).
  Experiments (kept, not part of the kernels or the site) live in `program/experiments/`; paths
  stay relative to `program/` (`use "experiments/lcf.ML"`).
- Sidecars: `program/newchecker.ML.dev.md`, `program/mktd3/dependent_typechecker.ML.dev.md`,
  `program/types/typetheory.ML.dev.md`, `program/nbg/nbg_compiler.ML.dev.md`,
  `program/types/universe_definitions.ML.dev.md`.

## SML conventions

- Portable SML'97 for Poly/ML and CakeML; non-ASCII characters in strings as `\ddd` escapes
  (details in `CAKEML_POLYML_GUIDE.md`).
- Explain every non-obvious choice in a `[WHY]` comment. Delete commented-out code, kernel files
  included; git keeps the history (`/botworkspace/AGENTS.md`, principle 5).
