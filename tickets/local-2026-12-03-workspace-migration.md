# Make the legacy workspace workflow usable from current checkouts

**State:** paused portability proposal; preserved as host-specific evidence; not submitted to GitLab
**Date:** 2026-12-03
**Priority:** medium

## Evidence

The repositories live under `/home/gdunaev`. `/botworkspace` does not exist.
`git remote -v` in set_theory_prover, foundations, and the website lists only
GitHub `origin` remotes, with no `gitlab` remote. Neither `gh` nor `glab` is on PATH.

`tools/regen_site_detached.sh` hardcodes `WS=/botworkspace`, creates its runs
directory before processing `--status`, and requires `gitlab/main` in each clone.
The workflow in PROJECT.dev.md therefore cannot be followed here as written.
The three repositories also refer to the absent `/botworkspace/AGENTS.md`;
the site README names an absent shared Markdown-rendering tool. The current
tracker state cannot be inferred from old ticket snapshots.

## Small follow-up steps

1. Establish and document the intended tracker endpoint and remote configuration;
   import these local drafts after checking for duplicate live issues.
2. Make workspace and regeneration remote configuration explicit, preserving the
   isolated clone boundary. Reject missing repositories/remotes before detaching.
3. Make `--status` read-only when no runs directory exists.
4. Update checkout-relative instructions in the three repositories and restore or
   replace the shared rendering tool separately.

## Acceptance

Status inspection creates no directories. A missing remote gives a foreground
diagnostic without starting a worker. Tests in temporary repositories verify
configuration and isolation without network calls, resets of working checkouts,
or publishing. Do not silently substitute GitHub publishing for the old workflow.

**Done when:** A separately approved portability change passes isolated status/preflight/isolation tests and documents its actual remote configuration; host absence alone is not a defect in the original workspace.
