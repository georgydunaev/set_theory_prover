---
name: Groups of open GitHub issues
description: Which issues are open, what is left, who holds them, what is free
---
Checked 2026-12-29 23:40 UTC on main a021440. # = set_theory_prover; the other repositories had no open issue. "Other project" = pull requests "Requested by G"; it is active, so fetch main and look at its branches before each part.
- Morty, 2026-12-28: whoever solves an issue checks it and closes it; decide independently.

Open (the same 10 as at 18:18 UTC, none closed since, no open pull request):
- #39: ours. On main: item 1 (PR 234, 236), item 2 except isProofFormula (PR 239, 247), item 4 with explicit selectors (PR 238), items 5 and 8. On branch claude/project-thread-7o6g1s: isProofFormula and the selector for PA's consistency scheme. Left after it: items 3, 6 (rest), 7. (Newer state: [mktds-issues.md](mktds-issues.md).)
- #111: other project, branch 7usxi3, last commit 22:41 UTC, computation not finished (last recorded: 127 of 11,632 theorems). Our il82xh is left behind. #5 is the parent and waits for it.
- #15: other project, branch cmydk6 (23:39 UTC, Ricci curvature). New on main: Christoffel symbols of a metric, Lie bracket, curvature, derivations (PR 244, 246, 248, 252, 254). Left: later chapters. Our branch pj78xn: do not merge.
- #18: other project, last new theorems 17:32 UTC (PR 228). Left: later chapters, part 2, quotients.
- #19: other project (PR 233, 18:06 UTC; no unmerged branch). Left: measure and integral, L^p, chapters 1, 2, 4 to 6, most of 3.
- #21: claimed by the other project, no new file since PR 222 (17:14 UTC). 80 SML files left in program/mktd1/library.
- #20: free, not started, long (Lean already proves it).
- #27: built. Close after the first site run that publishes the new data (full run Sunday 3 January); the site's MKTD1A/proofs are still of 27 December.
- #40: postponed by Morty.

Closed, but doubtful: #8, its theorems have the premise DerivesLoebSteps, proved for no list (#111).
#206, #207, #124: checked independently, a related gap closed by PR 235.
Most pull requests of the other project up to PR 233 say that the gate was not run.

Branches left behind: il82xh, pj78xn, nxron6 (co-author rule, merged as PR 237 and its like), develop (2023); foundations release1 (2024), fix/thm-right-in-sound-citation, claude/project-thread-cifxxg.
