---
name: GitHub contributions and commit addresses
description: Why Morty's commits were missing on GitHub, and the co-author rule
---
- Checked 2026-12-29 on the default branches of all repositories (6290 commits): about half of the commits carried an address that GitHub linked to no account, so they did not count as Morty's contributions. Others are by Claude, by other AIs, or have placeholder addresses.
- Fix: Morty added the project address to the GitHub account on 2026-12-29. That repairs old commits too, with no history rewrite. Commits in private repositories count publicly only when "Private contributions" is switched on in the profile.
- Rule: every commit ends with the co-author line written in the file CLAUDE.md of the repository. Morty wants it in all projects. Since 2026-12-29 it is on the default branch of all repositories: `CLAUDE.md` at the root, in the two website repositories in the folder .claude (theory_chain ignores that folder, so root there). A new repository needs the same file. Both websites serve every file of their repository, also dot folders (checked 2026-12-29), so that file is readable by its address; nothing links to it.
- Never rewrite history for this; never write another address of Morty's into a repository.
