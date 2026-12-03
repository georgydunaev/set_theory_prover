# ASTRA-10: Triage the local tickets Astra wrote on 2026-12-03

Status: done (2026-12-03; preservation-based triage and explicit achievement checks; user overrides deletion)
Reviewer: operator's local agent, 2026-12-03

## Evidence

Astra added 28 files `set_theory_prover/tickets/local-2026-12-03-*.md` and 10 in
`foundations/tickets/`, all marked "local draft; not submitted to GitLab". Problems:

- `local-2026-12-03-workspace-migration.md` describes Astra's own machine (`/home/gdunaev`, no
  `/botworkspace`, `origin` remotes, no `gh`). That is not a defect of the repository: in the
  workspace `/botworkspace/AGENTS.md`, the `gitlab`/`github` remotes and
  `regen_site_detached.sh` all exist. Same for `local-2026-12-03-compiler-bootstrap-timeout.md`
  and `local-2026-12-03-compiler-selection.md` if they only concern Astra's host.
- Many tickets are follow-ups of the unapproved feature work (ASTRA-08): bounded-conversion,
  computation-contract, computation-inspector, full-normalization, normalization-metatheory,
  bootstrap-data-and-checker, typed-proof-bootstrap.
- Several overlap (canonical-graph-realization / canonical-graph-export-drift / foundations
  canonical-graph-scope; set-rank-construction / set-image-replacement / tight-indexed-unions /
  foundations tight-universe-proof-gap).
- Tickets have no "how do we know it is done" line in several cases (memory rule: every ticket
  states its achievement check).

## Task

1. Delete the tickets that only describe Astra's host environment (list them in the commit
   message).
2. Merge overlapping tickets into one file each; keep the evidence.
3. Mark tickets that depend on ASTRA-08's outcome as `State: blocked on ASTRA-08`.
4. Give every remaining ticket a "Done when" line.
5. Write `AstraTasks/reports/ASTRA-10_ticket_triage.md`: a table old file -> action
   (deleted / merged into X / blocked / kept), so the operator can file the kept ones in GitLab.

## Done when

No environment-only ticket remains, every remaining 2026-12-03 ticket has a "Done when" line,
and the triage table exists.
