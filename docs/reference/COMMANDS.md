# Commands

Every command of this repository, by purpose. The few that one really needs are in `PROJECT.dev.md`; commands on one source file: `./obelisk --help`.
A new command gets a row here, not in `PROJECT.dev.md`.

All commands run from the root of this repository unless stated otherwise. Its neighbours `foundations` and `obeliskproofassistant.github.io` are expected in the same folder.
`testing/` is a folder beside them, written by the detached runs (`OBELISK_WS` names the folder that holds all of these; without it, `/botworkspace` if this repository is there, else the folder beside this repository: `tools/workspace_paths.py`). Do not run two large Poly/ML jobs at once (4 GiB container limit).

## Set up a container
- `apt-get install -y polyml libpolyml-dev strace`; for the articles also
  `apt-get install -y --no-install-recommends texlive-latex-extra texlive-fonts-recommended texlive-science lmodern`.
- The full gate runs in the cloud: put this repository, `foundations` and `obeliskproofassistant.github.io` side by side.
  Every step has to pass there too. The full site run takes place in the cloud: `tools/full_run_cloud.sh`. It installs Rocq (`coq`). It installs CakeML too (`tools/install_cakeml.sh`).
- For a change in `program/base/` or `formal/rocq/`: `apt-get install -y --no-install-recommends coq` (10 seconds), then `python3 -m unittest tests.test_base_rocq` (about 100 seconds). For the CakeML files: `bash tools/install_cakeml.sh`. Without them these tests skip themselves.
- One large Poly/ML job at a time, with `--maxheap 3300`.

## Check

| Task | Command |
|---|---|
| Check what has changed since `main`: it chooses among the commands below, calls them, and says what it did not check | `./obelisk check [--list] [--base COMMIT]` (`tools/check_changes.py`) |
| Check a list of theorems, loading only what they use (development aid, no reports) | `bash tools/check_selected.sh --mktd3 NAME...` (records, definitions `In_X`/`X`) or `--mktd1 NAME...` (library theorems, `Def...` certificates, index entries) |
| The smallest checks that fit the files changed since a commit, without the gate's memory; GitHub runs them for every pull request (`CHECKS_AND_RUNS.md`, "What runs again") | `python3 tools/changed_checks.py origin/main [--list]` |
| Wait for the checks of a pull request on GitHub and see how they ended, before the merge (usually one to three minutes) | `python3 tools/wait_for_checks.py NUMBER` |
| Write a proof in the language of MKTD1A step by step: each step is checked at once, and the answer says what is known and what is left to show (`help` in the session lists its words) | `./obelisk session [FILE.mktd1]` (`tools/mktd1_session.py`); test: `python3 tests/test_mktd1_session.py` |
| Check a theory file and all that it uses anew, with nothing that earlier checks have saved (`tools/theory_states.py`); normally not needed | `./obelisk compile --fresh FILE.obt` |
| Compile `main` of a theory file with nothing that is kept of earlier programs (`tools/kept_programs.py`), for a program that is given to others | `./obelisk compile --fresh FILE.obt -o PROGRAM` |
| Which names of a theory file another text declares too, so that no file can use both (`tools/check_texts.py FILE.obt` says it as well) | `python3 tools/theory_names.py FILE.obt ...` |
| Check before the merge of pedestal or library changes: only the steps that read a changed file (`CHECKS_AND_RUNS.md`, "What runs again") | `bash tools/verify_pedestals.sh --changed` |
| Every step of the standard gate | `bash tools/verify_pedestals.sh` |
| Every step, also the slow tests: the scheduled full run does this; by hand it needs a reason, which is kept with the times of the run | `bash tools/verify_pedestals.sh --full --because "REASON"` |
| Check the libraries of MKTD1A or MKTDS that have changed and those that use them (`LIBRARIES.md`) | `python3 tools/libraries.py check mktd1`, or `mktds` (`try mktds FILE`: only this library and what it uses, for work on a proof; `list`: who uses whom; `run mktd1 FILE.ML`: with all libraries loaded) |
| Full MKTD1A load (every entry and proof) | `cd program && poly -q --maxheap 3300 --use mktd1/main/all.ML </dev/null` |
| MKTD3 library, `.mktd3` programs and bridge | `poly -q --maxheap 1500 --use program/bridge/assistant.ML </dev/null` |
| Test NBGT | `python3 tests/test_nbgt_pedestal.py` |
| Test BASE | `python3 tests/test_base_pedestal.py` |
| Check all proofs of BASE with the checker written as a theory file (`program/obt/checkers/base_checker.obt.dev.md`) | `python3 tools/check_base_in_obt.py`; test: `python3 tests/test_base_checker.py` |
| Check the proof that this checker prints only theorems of BASE | `./obelisk check program/obt/checkers/base_checker_correct.obt`; test, with mistakes put into the checker: `python3 tests/test_base_checker_correct.py` |
| The same for MKTD3 (`program/obt/checkers/mktd3_checker.obt.dev.md`) | `python3 tools/check_mktd3_in_obt.py`; test: `python3 tests/test_mktd3_checker.py`; the proof that it is correct: `./obelisk check program/obt/checkers/mktd3_checker_correct.obt`, test: `python3 tests/test_mktd3_checker_correct.py` |
| The same for MKTD1A (`program/obt/checkers/mktd1a_checker.obt.dev.md`) | `python3 tools/check_mktd1a_in_obt.py`; test: `python3 tests/test_mktd1a_checker.py`; the proof that it is correct: `./obelisk check program/obt/checkers/mktd1a_checker_correct.obt`, test: `python3 tests/test_mktd1a_checker_correct.py` |
| The same for NBGT (`program/obt/checkers/nbgt_checker.obt.dev.md`) | `python3 tools/check_nbgt_in_obt.py`; test: `python3 tests/test_nbgt_checker.py`; the proof that it is correct: `./obelisk check program/obt/checkers/nbgt_checker_correct.obt`, test: `python3 tests/test_nbgt_checker_correct.py` |
| The same for MKTD2, with its strict rules (`program/obt/checkers/mktd2_checker.obt.dev.md`) | `python3 tools/check_mktd2_in_obt.py`; test: `python3 tests/test_mktd2_checker.py`; the proof that it is correct: `./obelisk check program/obt/checkers/mktd2_checker_correct.obt`, test: `python3 tests/test_mktd2_checker_correct.py` |
| The same for MKTDS (`program/obt/checkers/mktds_checker.obt.dev.md`) | `python3 tools/check_mktds_in_obt.py`; test: `python3 tests/test_mktds_checker.py`; the proof that it is correct: `./obelisk check program/obt/checkers/mktds_checker_correct.obt`, test: `python3 tests/test_mktds_checker_correct.py` |
| The same for all of MKTDS with the library of selector proofs, in parts; about two hours, 11 GB of memory; in no gate; `--only NAME ...`: some theorems with what they use | `python3 tools/check_mktds_library_in_obt.py`; test with one library file: `python3 tests/test_mktds_library_checker.py` |
| Compile `main` of a theory file with CakeML in place of Poly/ML (`program/experiments/cakeml/cakeml.dev.md`) | `bash tools/install_cakeml.sh` once, then `./obelisk compile FILE.obt -o PROGRAM --target cakeml` |
| One Python test (each drives Poly/ML, run one at a time); every test is in the gate | `python3 -m unittest tests/test_<name>.py` |
| Check that no new statement has more than 160 symbols (runs in every site run; `--all` prints the sizes) | `python3 tools/check_statement_sizes.py [GENERATED_DIR]` |
| Check that the book, both sites and these docs name entries, numbers and statuses as the generated report does (run after regeneration) | `python3 tools/check_references.py` |
| Check website links after regeneration | `python3 ../obeliskproofassistant.github.io/tools/check_html_links.py` |
| Say whether a source file has the syntax of its format: grammars `docs/reference/syntaxes/grammars/*.peg`, defined and printed in `docs/reference/syntaxes/*_file_syntax.tex` | `python3 tools/peg.py docs/reference/syntaxes/grammars/obt.peg FILE...` |

## Theory files and texts

| Task | Command |
|---|---|
| Check the formalised texts (`texts/<TEXT>/*.obt`), the changed files only; `--all` every file, in one Poly process where that ends. The gate and the site generation do not check them: `tools/regen_site_detached.sh` starts a complete check, detached, when the last one began more than 6 days ago (result: `testing/texts/status.txt`, `report.txt`) | `python3 tools/check_texts.py [TEXT...] [FILE.obt...] [--all] [--detach]` |
| Print a theory file as the type checker reads it, with its sections, local notation, `where`, `calc` and `proof ... qed` written out (decision `mktd3/local-notation`) | `python3 tools/theory_notation.py FILE.obt` |
| Translate a Standard ML program to a theory file with all types written; what it cannot translate is refused with the line | `python3 tools/sml_to_obt.py FILE.ML ... -o FILE.obt` |
| Print a theory file with the arguments that its proofs leave out written in, as the type checker reads it (decision `mktd3/left-out-arguments`) | `python3 tools/theory_arguments.py complete FILE.obt` |
| Leave out the arguments of theorems that can be found again, in the proofs of theory files; each shorter proof is checked, and nothing but proofs changes. Without `--write` it only counts | `python3 tools/theory_arguments.py shorten FILE.obt ... [--write]` |
| Count the definitions of the texts that have a checked example (`Example`, `Counterexample`), only one in a comment, or none; `--missing` and `--prose` list them (decision `mktd3/examples`) | `python3 tools/definition_examples.py [--missing] [--prose] [FOLDER or FILE...]` |
| Write the theory file of a file of proof steps over ZFCT (`texts/continuum_hypothesis/*.steps`; the language and the search are described at the head of the tool). The `.obt` file is generated: change the `.steps` file | `python3 tools/set_proofs.py [--only LEMMA] FILE.steps` |
| Carry the proofs from V = L over into L: writes `texts/continuum_hypothesis/*_in_l.obt` (all but `axioms_in_l` and `tarski_in_l`) from the `.steps` files; run it after a change of one of these | `python3 tools/proofs_in_l.py` |

## The website and its PDFs

| Task | Command |
|---|---|
| Regenerate the website (`../obeliskproofassistant.github.io/`: `ZFCT/`, `NBGT/`, `MKTDS/`, `MKTD1A/`, `MKTD2/`, `MKTD3/`, `BASE/`, `ROCQ/`, `LEAN3/`, `LEAN4/`, `HoTT/`, `DIHoTT/`, `AnTT/`, `HiObTT/`, `CuAgda/`, `SimplexTT/`, `ISABELLE/`, `Metamath/` pages, `generated/` data) | `bash tools/export_site.sh [--saved-heap] [--changed]`: runs `program/<system>/site/export_<SYSTEM>.ML` for every system in a process of its own with its own time limit, in parallel where the container has 8 GiB or more (below that one at a time), then publishes their pages in a fixed order, checks the links and certifies the reports. A system that fails does not stop the others (exit status 3). With `--changed`, a system whose inputs and published pages are as after its last render is skipped (`tools/render_inputs.py`). Do not edit sources while it runs. |
| Regenerate the pages of one system (development; no certificate) | `bash tools/export_site.sh --only ZFCT\|NBGT\|MKTDS\|MKTD1A\|MKTD2\|MKTD3\|BASE\|ROCQ\|LEAN3\|LEAN4\|HoTT\|DIHoTT\|AnTT\|HiObTT\|CuAgda\|SimplexTT\|ISABELLE\|Metamath` (several: `--only "ROCQ LEAN4"`) (each `program/<system>/site/MKTDn_html_generator.ML` also runs alone with `poly -q --use`) |
| Test and regenerate without waiting: gate + export + checks in clones under `testing/` reset to the latest `main` of the remote `gitlab` (`CHECKS_AND_RUNS.md`, "The remotes"), then commit and push the generated files | `bash tools/regen_site_detached.sh [--full]`; result: `bash tools/regen_site_detached.sh --status`; progress page `testing/progress.html` (bars, steps, log; refreshes every 5 s); wait: `bash tools/regen_site_detached.sh --wait` (in the background; one waiter in total, on the newest run: runs are sequential). Order: the light systems (ZFCT, NBGT, ROCQ, LEAN3, LEAN4) exported and published, then the export of all systems, checks, publish, then the gate (final status PASS or `PUBLISHED …, gate FAIL`). Each launch also starts the PDF lane `tools/publish_pdfs_detached.sh [--force]` (models and book rebuilt when their sources changed, pushed to the site in minutes; `testing/progress_pdf.html`) |
| Debug the site generators without reloading the MKTD1A pedestal and library (development aid, never writes `generated/`) | `bash tools/heap_debug.sh save` once per pedestal/library change, then `bash tools/heap_debug.sh gen [FILE.ML...]` (output in `build/heap/gen/`). The detached site run exports from such a state in its own clone, saved once per library fingerprint. |
| Make the outlines of the libraries, the theories of `texts/` over MKTD3 or ZFCT and the selector proofs of `program/mktds/` over MKTDS (chapters and titles: `docs/reference/library_outlines.txt`; comments of the definitions of the selector proofs: `docs/reference/selector_proofs_comments.txt`; decisions `mktd3/libraries`, `mktds/library`; the PDF lane runs it when they changed) | `python3 tools/library_outlines.py SITE [FOLDER...]`, after `papers_index.py` has published the texts |
| Split the published outlines into parts again, after a change of the size of a part (`tools/publish_pages.py` does it for each new page; decision `mktd1/outline-parts`) | `python3 tools/outline_parts.py SITE [SYSTEM...]` |
| Write the pages of the words and signs that displayed proofs link to (texts: `docs/reference/proof_words.txt`; decision `systems/proof-words`; the PDF lane runs it when they changed) | `python3 tools/proof_words.py SITE`, after the pages of the texts; `--check` reads the texts only |
| Typeset the outlines of the site as PDFs (`<SYSTEM>/<SYSTEM>_outline.html` -> `outlines/<SYSTEM>.pdf`, coloured, with links inside the PDF, except to the sources named at its beginning; the comment at the beginning of an outline is written in `docs/reference/outline_intros.txt`; the PDF lane runs it in the full run) | `python3 tools/outline_pdfs.py SITE [SYSTEM...]` |
| Build the syntax, rule, model and categorical-semantics articles `docs/reference/{syntaxes,rules,models}/*.tex`; `--publish` copies the PDFs to `../obeliskproofassistant.github.io/{syntaxes,rules,models,catmodels}/`; `--lean` / `--rocq` also build the Lean aid `formal/lean/` / the Rocq aid `formal/rocq/` (their `TypeTheory` files are generated by `python3 formal/gen_typetheory.py`, whose `--check` compares them with `program/mktd1/pedestal/typetheory.ML`) | `bash tools/build_models.sh [--publish] [--lean] [--rocq]` |
| Write the zip file with everything: the four public repositories without their history (a press on the obelisk picture of the website downloads it). GitHub does it on the first of each month and keeps each one as a release (`.github/workflows/snapshot.yml`) | `python3 tools/snapshot.py ZIP`; test: `python3 tests/test_snapshot.py` |

## Generated code and reports

| Task | Command |
|---|---|
| Regenerate the canonical serialiser and global syntactic order `program/mktd1/pedestal/codec.ML` after changing a datatype in `program/mktd1/pedestal/typetheory.ML` (`program/mktd1/pedestal/codec.ML.dev.md`); `--check` only compares | `python3 tools/gen_codec.py [--check]` |
| Regenerate the passes over proof terms that follow the shape of the constructors (subproofs, constructor names, occurrence of variables, builders `X_prf`), `program/mktd1/pedestal/proof_passes.ML`, after changing `Prf_p` in `program/mktd1/pedestal/typetheory.ML` | `python3 tools/gen_proof_passes.py [--check]` |
| Regenerate the evidence register (docs/generated/EVIDENCE_REGISTER.txt, #8125) | `python3 tools/evidence_register.py` (`--check` in the gate) |
| Regenerate the MKTD3 axiom footprint | `poly -q --maxheap 1500 --use tools/mktd3_axiom_footprint.ML </dev/null` |
| Write all reports of `docs/generated/`: `tools/regen_site_detached.sh` starts it when the last one began more than 6 days ago, detached, and it pushes the changed reports | `python3 tools/write_reports.py --detach`; result: `testing/reports/status.txt` |
| List the repeated patterns of the MKTD3 library and of its theory file (`docs/generated/MKTD3_REPETITIONS.txt`, `MKTD3_THEORIES_OBT_REPETITIONS.txt`); of another theory file | `python3 tools/repetitions.py`; `python3 tools/repetitions.py --obt FILE.obt` |
| List the repeated proof fragments and the theorems of one statement (#8450): MKTD3 `.mktd3` (`docs/generated/MKTD3_PROOF_REPETITIONS.txt`, written with the patterns above); MKTD1A named theorems (`docs/generated/MKTD1A_PROOF_REPETITIONS.txt`, from the state of `tools/heap_debug.sh save`; minutes, run detached; the first 300 rows of each list, `--every-row` writes all to `build/`) | `python3 tools/repetitions.py --nbg`; `python3 tools/repetitions.py --mktd1` |
| List the theorems of `program/mktd3/library/nbg_*.mktd3` with the `.mktd3` theorems that state the same (#8449, `docs/generated/MKTD3_FACT_SOURCES.txt`) | `python3 tools/repetitions.py --sources` |
| Median size of a theorem in each system, and the statements above 3 times the median | `python3 tools/theorem_size_median.py [GENERATED_DIR] [--list]` |

## Agents of Claude Code, and pushing

| Task | Command |
|---|---|
| Find claims without evidence, or with less than their wording says, in given texts (an agent of Claude Code, reads only) | ask Claude Code for the agent `unsubstantiated-claims` (`.claude/agents/unsubstantiated-claims.md`) and name the texts |
| Find the most serious inefficiencies of the proof assistant, in computing time and in work for authors, each with a measurement (an agent of Claude Code, changes nothing) | ask Claude Code for the agent `inefficiencies` (`.claude/agents/inefficiencies.md`) |
| Find the ten most costly unnecessary repetitions in the code (an agent of Claude Code, reads only) | ask Claude Code for the agent `unnecessary-repetitions` (`.claude/agents/unnecessary-repetitions.md`); `python3 tools/repeated_statements.py` lists the theorems of `texts/` that are stated twice |
| List the theorems with the longest proofs of every system, measured in the sources in seconds; an agent of Claude Code says why each is long and what shortens it (reads only) | `python3 tools/long_proofs.py [--rows N] [SYSTEM or FOLDER or FILE ...]`; ask Claude Code for the agent `long-proofs` (`.claude/agents/long-proofs.md`) |
| List the definitions, lemmas, axioms and rules that nothing else refers to (Morty, 2026-12-30), in `docs/generated/unused.txt`, whose head says what counts as a use; written with the other reports, too | `python3 tools/unused_names.py` (20 s; MKTD1A is taken over from the last list); with `--mktd1a` that system too (Poly/ML, about 2 minutes more after a change of its library) |
| Find out from the notes, pull requests, failed checks and transcripts what costs Claude time or causes mistakes here, and what would end it (an agent of Claude Code, reads only) | ask Claude Code for the agent `work-obstacles` (`.claude/agents/work-obstacles.md`) |
| Improve the wording of given texts, here, in the book or on the website, without changing what they claim (an agent of Claude Code, edits files) | ask Claude Code for the agent `wording` (`.claude/agents/wording.md`) and name the texts; read its changes before the commit |
| Push the local branches of this repository and of those next to it in the background, about every half an hour, 2 to 3 minutes apart (commits only; never `main`, never forced) | `bash tools/push_branches_detached.sh [DIR...]`; `--status`, `--stop`, `--dry-run` |

After regenerating, commit the website repository separately.

Use stable theorem and definition names in prose, links, tests and model articles. Section catalogs derive their positions from `program/mktd1/library/order_secN.txt`. Outline rows are numbered in reading order. A header in `docs/reference/plain_words.txt` takes the form `@ thm_union`. In TeX, `\indexentry{thm_union}` links the name to its proof page.
