# tickets/

Text snapshots of tickets, written by the local GitLab server when an issue was created, or by
earlier agents. They are a record, not the tracker: the local GitLab (`/botworkspace/AGENTS.md`
section 6) is the only tracker and holds the current state. Since 2026-12-04 (#8120) the server
writes no new snapshot here, and when an issue is closed through the API it moves the issue's
snapshot to `archive/tickets/` (`mybot/local-gitlab/local_gitlab_views/storage_helpers.py`,
`archive_closed_ticket_snapshot`); commit that move with your next commit. If an issue is closed
another way, move its snapshot yourself.

Snapshots of closed issues and older ticket files were moved to `archive/tickets/` on 2026-12-04
(#8120); keep here only the snapshots of open issues and the `local-2026-12-03-*.md` files.

The previous version of this README (an October 2026 review of 20 early tickets) is in git history.
