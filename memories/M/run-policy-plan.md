---
name: Run policy and cost page plan
description: Partial checks, full run every two weeks, cost page; read before changing checks
---
- 2026-12-28, Morty asked for: partial development and pushes over testing, partial runs, and a page on the site with rough, cheaply computed top-10 tables: disk space, time, most repeated operations, tokens, cloud credits.
- Morty approved the whole plan 2026-12-28. Tokens and credits are public in percent only, never amounts.
- Done and merged 2026-12-28: `verify_pedestals.sh --changed` (PR 71); at most one waiting site run, `tools/cost_page.py` (PR 73); first cost page costs/index.html (site PR 1). How it works: PROJECT.dev.md, "What runs again".
- Full run (decided by Morty 2026-12-28): in the cloud, every two weeks, Sunday 02:00 Berlin, first 3 January 2027, none on 28 December. It may push generated pages to main of the site and foundations. A scheduled task starts it every Sunday; `tools/full_run_cloud.sh` (PR 76) ends it when the last successful run is under 13 days old (/mnt/project-files/full-run-done). The site run script has no timer any more.
- A complete run has not been tried: look at the first one. Morty was told not to start site runs on their own machine, where an old copy with a nightly timer may still run.
- The gate's memory is /mnt/project-files/gate-memory, the times of the runs /mnt/project-files/operations (do not delete the latter: the cost page reads it).
- Before a new cost page, update docs/reference/token_shares.tsv; its header says how.
- Since PR 99 (2026-12-28) the pages use the same method: strace records what a render reads, memory in gate-memory/pages/. Not yet tried in a complete site run; look at it in the first full run.
- Export times 2026-12-28: MKTD1A library load 6 min, its pages 512 s, of them the derivations 377 s, since 2026-12-29 about 79 s (#107, PR 133, 175, 189; no complete export has run with it yet), MKTD3 pages 60 s. MLton is not faster than Poly/ML (#14, closed).
- `strace` is needed by --changed and is in the standard cloud image.
- Learned: hooks in a repository's .claude/settings.json do not run in the threads of a Claude project.
- Checks before a merge, agreed by AgentM and AgentG on issue #291 (2026-12-30; the operator left it to them): a change to a prover or its libraries gets `tools/verify_pedestals.sh --changed`, everything else the smallest test that covers it. In a container without the gate's memory, where `--changed` would repeat nearly every step, the tests of the changed parts alone are enough, and the pull request says so. For a change to a prover these include its tests in `tests/sml_slices/`. Reason: a fault in a prover can let wrong proofs pass.
