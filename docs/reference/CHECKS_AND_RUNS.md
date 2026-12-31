# Checks and runs

What the checks look at, when they run again, and how the site run works. The commands themselves: `COMMANDS.md`.

## Tests and the gate

(#8189) Every `tests/test_*.py` runs in `tools/verify_pedestals.sh` (its own
step, step 5j, or step 7 in `--full`); step 0a checks this. Steps 5j and 7 run two tests at a time (step 7 three on a large machine of the cloud)
where the memory limit is at least 8 GiB, so a test writes to temporary directories only. In the cloud the gate runs three
files of `tests/sml_slices/` at a time (operator, 2026-12-28), elsewhere one. The time limit of a command in a test stops endless loops and is
no measure of speed: at least 100 s, or other work on the machine makes the test fail. `polyc` links with a C compiler (#8190):
`test_sml_modules.py` and one test of `test_file_commands.py` need `gcc`, which
`mybot/host_tasks/46-install-gcc-for-polyc-in-worker.sh` installs from the host. A test that lacks a program skips itself.
The gate does not fail then: it names each such test with its reason, does not remember it as passed, and says so in its
last line (`tools/skipped_tests.py`).

## What runs again

`./obelisk check` without a file applies this section to your changes; the rule it follows is in the first comment of `tools/check_changes.py`.

(Operator, 2026-12-21 and 2026-12-28.) Pushing a branch waits for no check. Before a merge,
`--changed` does again only what a change can affect:
- *Pages.* A system is not rendered again while every file that its last render read, and each of its published pages,
  is as it was (`tools/render_inputs.py`).
- *Gate.* With `--changed`, a step or test that passed is not repeated while every file it read is as it was
  (`tools/step_memory.py`). `strace` records what a step or a render reads, also through Python
  (`apt-get install strace`); without it every step runs and every system is rendered. A few quick steps run every time (`step_always`), and the slow tests only with `--full`. A step reads its
  own text in the gate, so a new step needs no list of files: write `step "ID. title" &&` before its `if`.
  `--changed` writes no `build/PEDESTAL_PASS.json`, because it did not run every step.
- *Libraries.* Inside a step, `tools/libraries.py` loads only the libraries that a change can affect (`LIBRARIES.md`).
- *Theory files.* A theory file is checked again after a change of itself, of the type checker, or of a statement or definition that it
  uses; what the type checker knows after the used files is saved and taken over (`tools/theory_states.py`). Both notice changes by themselves.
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

## The detached run

`tools/regen_site_detached.sh`
works only in
`testing/` beside this repository (`OBELISK_WS` names the folder that holds both; `COMMANDS.md` says what holds without it), in its own clones of this repository, `foundations` and the site, so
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

The PDFs are published by a run of their own, `tools/publish_pdfs_detached.sh`. A file over 100 MB, which GitHub refuses, is left out
there: its last published version stays, the others are published, and the status is FAIL with the name of the file. The status
also names each file over 50 MB.

After the links, a full run also executes the tests of the website (its folder `tests/`); their logs are in `site-tests/` of the run.
The links are checked once, as the last step of a site run: it waits until the PDF lane, which it starts after the pages of the systems, has published
the outlines of the libraries and the other pages, and checks the site as it is on `main` then. A lane that you start by hand checks no links.

## The remotes

GitHub is the remote of every cloud session, and there `tools/full_run_cloud.sh` gives GitHub also the name `gitlab`, which the
detached run uses. The issues are on GitHub; ticket numbers from #8000 on are older and belong to the GitLab of the operator's machine.

On the operator's machine there are two remotes with one history (operator, 2026-12-03). `main` is written through `gitlab` (the
container of that machine) and through GitHub (everybody else). The host's `scripts/pushingwatchdog.sh` merges the two both ways; a real conflict
becomes a report in `GlobalTickets/`. To keep conflicts away:
- Do not commit generated outputs: `generated/` in `foundations` and in the site (this
  repository holds none). Generate them locally to look at them if you
  like, but leave them uncommitted. `tools/regen_site_detached.sh` is the only writer.
- Every clone sets the driver once (agents without gitlab, too):
  `git config merge.generated.driver true`. A merge then keeps one side of a generated file
  instead of conflicting, and the next regeneration rewrites it. (The scripts here set it
  themselves; the PDF lane's clones use `cp %B %A`, which keeps the new output.)
- Merge, do not rebase, commits that are already on the other remote (rebasing copies them
  under new ids). `scripts/workspace.sh pull` does this automatically.
- Agents without gitlab access: `git pull` from GitHub before starting and push small commits
  often, so the two sides drift apart as little as possible.
