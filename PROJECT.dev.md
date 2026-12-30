# PROJECT.dev.md: set_theory_prover

Workspace rules are in `/botworkspace/AGENTS.md`, definitions in `FACTBOOK.md`, display rules in
`docs/want/PRESENTATION_RULES.md`. This file covers only commands and module boundaries here.

## Commands

All commands run from `/botworkspace/set_theory_prover` unless stated otherwise. Do not run two
large Poly/ML jobs at once (4 GiB container limit).

| Task | Command |
|---|---|
| Check a list of theorems, loading only what they use (development aid, no reports) | `bash tools/check_selected.sh --mktd3 NAME...` (records, definitions `In_X`/`X`) or `--mktd1 NAME...` (library theorems, `Def...` certificates, index entries) |
| Debug the site generators without reloading the MKTD1A pedestal and library (development aid, never writes `generated/`) | `bash tools/heap_debug.sh save` once per pedestal/library change, then `bash tools/heap_debug.sh gen [FILE.ML...]` (output in `build/heap/gen/`). The detached site run exports from such a state in its own clone, saved once per library fingerprint. |
| Check before the merge of pedestal or library changes: only the steps that read a changed file ("What runs again" below) | `bash tools/verify_pedestals.sh --changed` |
| Every step of the standard gate | `bash tools/verify_pedestals.sh` |
| The smallest checks that fit the files changed since a commit, without the gate's memory; GitHub runs them for every pull request ("What runs again" below) | `python3 tools/changed_checks.py origin/main [--list]` |
| Every step, also the slow tests: the scheduled full run does this; by hand it needs a reason, which is kept with the times of the run | `bash tools/verify_pedestals.sh --full --because "REASON"` |
| Full MKTD1A load (every entry and proof) | `cd program && poly -q --maxheap 3300 --use mktd1/main/all.ML </dev/null` |
| MKTD3 library, `.mktd3` programs and bridge | `poly -q --maxheap 1500 --use program/bridge/assistant.ML </dev/null` |
| Test NBGT | `python3 tests/test_nbgt_pedestal.py` |
| Check the libraries of MKTD1A or MKTDS that have changed and those that use them ("Libraries" below) | `python3 tools/libraries.py check mktd1`, or `mktds` (`list`: who uses whom; `run mktd1 FILE.ML`: with all libraries loaded) |
| Test BASE | `python3 tests/test_base_pedestal.py` |
| Check all proofs of BASE with the checker written as a theory file (`program/obt/checkers/base_checker.obt.dev.md`) | `python3 tools/check_base_in_obt.py`; test: `python3 tests/test_base_checker.py` |
| The same for MKTD3 (`program/obt/checkers/mktd3_checker.obt.dev.md`) | `python3 tools/check_mktd3_in_obt.py`; test: `python3 tests/test_mktd3_checker.py` |
| The same for MKTD1A (`program/obt/checkers/mktd1a_checker.obt.dev.md`) | `python3 tools/check_mktd1a_in_obt.py`; test: `python3 tests/test_mktd1a_checker.py` |
| The same for NBGT (`program/obt/checkers/nbgt_checker.obt.dev.md`) | `python3 tools/check_nbgt_in_obt.py`; test: `python3 tests/test_nbgt_checker.py` |
| Regenerate the website (`../obeliskproofassistant.github.io/`: `ZFCT/`, `NBGT/`, `MKTDS/`, `MKTD1A/`, `MKTD2/`, `MKTD3/`, `BASE/`, `ROCQ/`, `LEAN3/`, `LEAN4/`, `HoTT/`, `DIHoTT/`, `AnTT/`, `HiObTT/`, `CuAgda/`, `SimplexTT/`, `ISABELLE/`, `Metamath/` pages, `generated/` data) | `bash tools/export_site.sh [--saved-heap] [--changed]`: runs `program/<system>/site/export_<SYSTEM>.ML` for every system in a process of its own with its own time limit, in parallel where the container has 8 GiB or more (below that one at a time), then publishes their pages in a fixed order, checks the links and certifies the reports. A system that fails does not stop the others (exit status 3). With `--changed`, a system whose inputs and published pages are as after its last render is skipped (`tools/render_inputs.py`). Do not edit sources while it runs. |
| Regenerate the pages of one system (development; no certificate) | `bash tools/export_site.sh --only ZFCT\|NBGT\|MKTDS\|MKTD1A\|MKTD2\|MKTD3\|BASE\|ROCQ\|LEAN3\|LEAN4\|HoTT\|DIHoTT\|AnTT\|HiObTT\|CuAgda\|SimplexTT\|ISABELLE\|Metamath` (several: `--only "ROCQ LEAN4"`) (each `program/<system>/site/MKTDn_html_generator.ML` also runs alone with `poly -q --use`) |
| Push the local branches of this repository and of those next to it in the background, about every half an hour, 2 to 3 minutes apart (commits only; never `main`, never forced) | `bash tools/push_branches_detached.sh [DIR...]`; `--status`, `--stop`, `--dry-run` |
| Test and regenerate without waiting: gate + export + checks in clones under `/botworkspace/testing/` reset to the latest `gitlab/main`, then commit and push the generated files | `bash tools/regen_site_detached.sh [--full]`; result: `bash tools/regen_site_detached.sh --status`; progress page `/botworkspace/testing/progress.html` (bars, steps, log; refreshes every 5 s); wait: `bash tools/regen_site_detached.sh --wait` (in the background; one waiter in total, on the newest run: runs are sequential). Order: the light systems (ZFCT, NBGT, ROCQ, LEAN3, LEAN4) exported and published, then the export of all systems, checks, publish, then the gate (final status PASS or `PUBLISHED …, gate FAIL`). Each launch also starts the PDF lane `tools/publish_pdfs_detached.sh [--force]` (models and book rebuilt when their sources changed, pushed to the site in minutes; `testing/progress_pdf.html`) |
| Regenerate the evidence register (docs/generated/EVIDENCE_REGISTER.txt, #8125) | `python3 tools/evidence_register.py` (`--check` in the gate) |
| Regenerate the MKTD3 axiom footprint | `poly -q --maxheap 1500 --use tools/mktd3_axiom_footprint.ML </dev/null` |
| List the repeated patterns of the MKTD3 library and of its theory file (`docs/generated/MKTD3_REPETITIONS.txt`, `MKTD3_THEORIES_OBT_REPETITIONS.txt`); of another theory file | `python3 tools/repetitions.py`; `python3 tools/repetitions.py --obt FILE.obt` |
| List the repeated proof fragments and the theorems of one statement (#8450): MKTD3 `.mktd3` (`docs/generated/MKTD3_PROOF_REPETITIONS.txt`, written with the patterns above); MKTD1A named theorems (`docs/generated/MKTD1A_PROOF_REPETITIONS.txt`, from the state of `tools/heap_debug.sh save`; minutes, run detached; the first 300 rows of each list, `--every-row` writes all to `build/`) | `python3 tools/repetitions.py --nbg`; `python3 tools/repetitions.py --mktd1` |
| List the proof expressions stated in SML with the `.mktd3` theorems that state the same (#8449, `docs/generated/MKTD3_FACT_SOURCES.txt`) | `python3 tools/repetitions.py --sources` |
| Check the formalised texts (`texts/<TEXT>/*.obt`), the changed files only; `--all` every file, in one Poly process where that ends. The gate and the site generation do not check them: `tools/regen_site_detached.sh` starts a complete check, detached, when the last one began more than 6 days ago (result: `testing/texts/status.txt`, `report.txt`) | `python3 tools/check_texts.py [TEXT...] [FILE.obt...] [--all] [--detach]` |
| Print a theory file as the type checker reads it, with its sections, local notation, `where`, `calc` and `proof ... qed` written out (decision `mktd3/local-notation`) | `python3 tools/theory_notation.py FILE.obt` |
| Write the theory file of a file of proof steps over ZFCT (`texts/continuum_hypothesis/*.steps`; the language and the search are described at the head of the tool). The `.obt` file is generated: change the `.steps` file | `python3 tools/set_proofs.py [--only LEMMA] FILE.steps` |
| Carry the proofs from V = L over into L: writes `texts/continuum_hypothesis/*_in_l.obt` (all but `axioms_in_l` and `tarski_in_l`) from the `.steps` files; run it after a change of one of these | `python3 tools/proofs_in_l.py` |
| Write all reports of `docs/generated/`: `tools/regen_site_detached.sh` starts it when the last one began more than 6 days ago, detached, and it pushes the changed reports | `python3 tools/write_reports.py --detach`; result: `testing/reports/status.txt` |
| Make the outlines of the libraries, the theories of `texts/` over MKTD3 and the selector proofs of `program/mktds/` over MKTDS (chapters and titles: `docs/reference/library_outlines.txt`; decisions `mktd3/libraries`, `mktds/library`; the PDF lane runs it when they changed) | `python3 tools/library_outlines.py SITE [FOLDER...]`, after `papers_index.py` has published the texts |
| Split the published outlines into parts again, after a change of the size of a part (`tools/publish_pages.py` does it for each new page; decision `mktd1/outline-parts`) | `python3 tools/outline_parts.py SITE [SYSTEM...]` |
| Typeset the outlines of the site as PDFs (`<SYSTEM>/<SYSTEM>_outline.html` -> `outlines/<SYSTEM>.pdf`, coloured, with links inside the PDF, except to the sources named at its beginning; the comment at the beginning of an outline is written in `docs/reference/outline_intros.txt`; the PDF lane runs it in the full run) | `python3 tools/outline_pdfs.py SITE [SYSTEM...]` |
| Say whether a source file has the syntax of its format: grammars `docs/reference/syntaxes/grammars/*.peg`, defined and printed in `docs/reference/syntaxes/*_file_syntax.tex` | `python3 tools/peg.py docs/reference/syntaxes/grammars/obt.peg FILE...` |
| Build the syntax, rule, model and categorical-semantics articles `docs/reference/{syntaxes,rules,models}/*.tex`; `--publish` copies the PDFs to `../obeliskproofassistant.github.io/{syntaxes,rules,models,catmodels}/`; `--lean` / `--rocq` also build the Lean aid `formal/lean/` / the Rocq aid `formal/rocq/` (their `TypeTheory` files are generated by `python3 formal/gen_typetheory.py`, whose `--check` compares them with `program/mktd1/pedestal/typetheory.ML`) | `bash tools/build_models.sh [--publish] [--lean] [--rocq]` |
| Regenerate the canonical serialiser and global syntactic order `program/mktd1/pedestal/codec.ML` after changing a datatype in `program/mktd1/pedestal/typetheory.ML` (`program/mktd1/pedestal/codec.ML.dev.md`); `--check` only compares | `python3 tools/gen_codec.py [--check]` |
| Regenerate the passes over proof terms that follow the shape of the constructors (subproofs, constructor names, occurrence of variables, builders `X_prf`), `program/mktd1/pedestal/proof_passes.ML`, after changing `Prf_p` in `program/mktd1/pedestal/typetheory.ML` | `python3 tools/gen_proof_passes.py [--check]` |
| One Python test (each drives Poly/ML, run one at a time); every test is in the gate | `python3 -m unittest tests/test_<name>.py` |
| Check that the book, both sites and these docs name entries, numbers and statuses as the generated report does (run after regeneration) | `python3 tools/check_references.py` |
| Check that no new statement has more than 160 symbols (runs in every site run; `--all` prints the sizes) | `python3 tools/check_statement_sizes.py [GENERATED_DIR]` |
| Median size of a theorem in each system, and the statements above 3 times the median | `python3 tools/theorem_size_median.py [GENERATED_DIR] [--list]` |
| Find claims without evidence, or with less than their wording says, in given texts (an agent of Claude Code, reads only) | ask Claude Code for the agent `unsubstantiated-claims` (`.claude/agents/unsubstantiated-claims.md`) and name the texts |
| Find the ten most costly unnecessary repetitions in the code (an agent of Claude Code, reads only) | ask Claude Code for the agent `unnecessary-repetitions` (`.claude/agents/unnecessary-repetitions.md`); `python3 tools/repeated_statements.py` lists the theorems of `texts/` that are stated twice |
| List the theorems with the longest proofs of every system, measured in the sources in seconds; an agent of Claude Code says why each is long and what shortens it (reads only) | `python3 tools/long_proofs.py [--rows N] [SYSTEM or FOLDER or FILE ...]`; ask Claude Code for the agent `long-proofs` (`.claude/agents/long-proofs.md`) |
| Improve the wording of given texts, here, in the book or on the website, without changing what they claim (an agent of Claude Code, edits files) | ask Claude Code for the agent `wording` (`.claude/agents/wording.md`) and name the texts; read its changes before the commit |
| Check website links after regeneration | `python3 ../obeliskproofassistant.github.io/tools/check_html_links.py` |

After regenerating, commit the website repository separately.

Use stable theorem and definition names in prose, links, tests and model articles. Section catalogs derive their positions from `program/mktd1/library/order_secN.txt`. Outline rows are numbered in reading order. A header in `docs/reference/plain_words.txt` takes the form `@ thm_union`. In TeX, `\indexentry{thm_union}` links the name to its proof page.

**Tests and the gate** (#8189). Every `tests/test_*.py` runs in `tools/verify_pedestals.sh` (its own
step, step 5j, or step 7 in `--full`); step 0a checks this. Steps 5j and 7 run two tests at a time
where the memory limit is at least 8 GiB, so a test writes to temporary directories only. In the cloud the gate runs three
files of `tests/sml_slices/` at a time (operator, 2026-12-28), elsewhere one. The time limit of a command in a test stops endless loops and is
no measure of speed: at least 100 s, or other work on the machine makes the test fail. `polyc` links with a C compiler (#8190):
`test_sml_modules.py` and one test of `test_file_commands.py` need `gcc`, which
`mybot/host_tasks/46-install-gcc-for-polyc-in-worker.sh` installs from the host. A test that lacks a program skips itself.
The gate does not fail then: it names each such test with its reason, does not remember it as passed, and says so in its
last line (`tools/skipped_tests.py`).

**What runs again** (operator, 2026-12-21 and 2026-12-28). Pushing a branch waits for no check. Before a merge,
`--changed` does again only what a change can affect:
- *Pages.* A system is not rendered again while every file that its last render read, and each of its published pages,
  is as it was (`tools/render_inputs.py`).
- *Gate.* With `--changed`, a step or test that passed is not repeated while every file it read is as it was
  (`tools/step_memory.py`). `strace` records what a step or a render reads, also through Python
  (`apt-get install strace`); without it every step runs and every system is rendered. A few quick steps run every time (`step_always`), and the slow tests only with `--full`. A step reads its
  own text in the gate, so a new step needs no list of files: write `step "ID. title" &&` before its `if`.
  `--changed` writes no `build/PEDESTAL_PASS.json`, because it did not run every step.
- *Libraries.* Inside a step, `tools/libraries.py` loads only the libraries that a change can affect ("Libraries" below).
- *Pull requests.* GitHub runs `tools/changed_checks.py` for each one (`.github/workflows/changed.yml`): quick checks of the
  source text, the changed theory files, and the tests of the changed tools. It names what it leaves to `--changed`, above
  all the pedestals and libraries of MKTD1A, MKTD3 and MKTDS. A merge need not wait for it.
- *Everything.* The gate without an option and `--full` skip nothing. `tools/regen_site_detached.sh --full` does
  every page, PDF and check, and the page of the costs. The site's `generated/PEDESTAL_PASS.json` names the last
  commit that passed it. The other site runs use `--changed` and leave the PDFs of the outlines to the full run.
  At most one site run waits, because it takes the newest commit when its turn comes.
  The full run takes place every two weeks, on a Sunday at 02:00 Berlin time, first on 3 January 2027, in the cloud (operator, 2026-12-28 and 2026-12-30): `tools/full_run_cloud.sh`.
- *Costs.* The gate and the export write the time of each operation to `operations/` beside the gate's memory, and
  `python3 tools/cost_page.py SITE` makes the site's `costs/index.html` from them. The shares of tokens and credits are
  in `docs/reference/token_shares.tsv`, which says how to write it.
The memory of the gate and, in its folder `pages/`, that of the pages are compared by content and hold for every
clone and branch: they are in `/mnt/project-files/gate-memory/` where the threads of a cloud project share that folder,
else in `build/gate-memory/` (`OBELISK_GATE_MEMORY` names another folder). Deleting them is always safe.

**Detached run and gate** (by AGENTS.md section 2 and principle 6). `tools/regen_site_detached.sh`
works only in
`/botworkspace/testing/`, in its own clones of this repository, `foundations` and the site, so
editing and committing here go on meanwhile; pull to receive its generated-file commits. The only
shared thing is memory: while the run uses Poly/ML, a foreground `tools/verify_pedestals.sh` refuses
to start (`testing/poly.lock`) unless the container has at least 8 GiB. A local gate in the
working checkout is optional; do not edit sources while one runs there. The export refuses to run unless
`build/PEDESTAL_PASS.json` names the newest commit that changes more than `docs/generated/` and matches the source fingerprint,
with no staged, unstaged, or untracked changes in `program/`, `tests/`, `tools/`,
`examples/`, or the script `obelisk`.
Commit the relevant changes first and then re-run the quick gate.
The gate removes an earlier stamp before starting and refuses to issue one if sources or that commit
change during the run; a commit of the generated reports alone does not count, because the site run
makes one while the gate runs. A passing run on uncommitted sources is useful for development but cannot authorize an
export. `python3 tools/pedestal_pass.py validate` checks the
stamp without loading the libraries. The exporter rechecks it after generation; a debugging
bypass (`OBELISK_SKIP_PEDESTAL_GATE=1`) removes the published certificate and publishes none.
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

`FACTBOOK.md` owns current definitions; `docs/reference/syntaxes/`, `docs/reference/rules/` and `docs/reference/models/` own the
reference syntaxes, derivation rules and semantic models (with proposals and proof obligations). This file owns development commands, and module
`.dev.md` sidecars own implementation invariants. Preserve the existing bootstrap
documents with distinct purposes: `BOOTSTRAP.md` is the executable walkthrough,
`BOOTSTRAP_CORRECTNESS.md` states the pilot's correctness contract,
`COMPUTATION_CONTRACT.md` specifies observable computation and resource failure,
and `docs/want/SELF_HOSTING_PLAN.md` holds the active route through theory files and the older proposal through ODL.
Link to those sources rather than copy their content into other documents.

## Module boundaries

Every Poly/ML load runs with `program/` as the current directory, so `use` paths are relative to
it (`use "mktd3/pedestal/dependent_syntax.ML"`). `program/` has one folder per system; the layout and
the rule of which folder may load which are in `program/README.md` (checked by
`tests/test_program_layout.py`; `tests/test_pedestals_decoupled.py`
checks that each pedestal stands alone).
An experiment that only reports, outside every gate: `tests/experiments/monad_laws.ML` (is substitution a monad?).

| Folder | Contents |
|---|---|
| `nbgt/`, `base/` | NBGT and BASE: pedestal, theorems, `site/` |
| `mktd1/pedestal/` | MKTD1A trusted base: `00_preamble.ML` to `07_theorems.ML` and the syntax files they load (`typetheory.ML`, `codec.ML`, ...) |
| `mktd1/tactics/`, `mktd1/library/` | MKTD1A tactics; MKTD1A definitions, theorems, index entries (`foundations.ML` is the load chain) |
| `mktd1/main/`, `mktd1/site/` | the MKTD1A loader (`all.ML`), entries, main and page generators |
| `mktd3/pedestal/`, `mktd3/library/` | MKTD3 trusted base (`dependent_*`); the reader of its records (`verified_theorems.ML`; constants and postulates in `library_base.ML`); proof expressions written in SML (`nbg_*.ML`) |
| `mktd3/theories/` | the MKTD3 library (`*.mktd3`), its readers and the writers of theory files |
| `obt/` | the type checker of theory files, and the theory files without a pedestal |
| `zfct/`, `rocq/`, `lean3/`, `lean4/`, `hott/`, `dihott/`, `antt/`, `hiobtt/`, `cuagda/`, `simplextt/`, `isabelle/`, `metamath/` | the pages of the theories in `obt/` |
| `mktd3/surface/`, `mktd3/odl/`, `mktd3/compiler/` | MKTD3 front ends: proof expressions with their reader and translator (untrusted), the ODL bootstrap and its compiler (kept and tested, no new features: decision `mktd3/self-hosting`) |
| `mktd2/` | the MKTD2 classification of MKTD3 records (no pedestal of its own) and its pages |
| `bridge/` | the MKTD3 session, its proof programs and the translator of their statements to the notation of MKTD1A |
| `shared/libs/`, `shared/html/` | system-free code: glyph names, notation roles, helpers; HTML tags, page frame, outline reader |
| `site/` | pages that span systems: symbol pages, certificates and the SML bundle |
| `experiments/` | kept experiments, not part of the pedestals or the site |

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

## Libraries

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
  change then reaches less. How to cut and what is left: `docs/want/plans/PLAN_14_SMALL_LIBRARIES.md`. `python3 tools/library_uses.py mktd1` (or `mktds`; minutes) shows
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

## SML conventions

- Portable SML; characters by name, HTML through `htmltags.ML` (AGENTS.md, principle 7).
- Explain every non-obvious choice in a `[WHY]` comment. Delete commented-out code, pedestal files
  included; git keeps the history (`/botworkspace/AGENTS.md`, principle 5).
