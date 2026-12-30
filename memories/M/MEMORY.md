# Memory of Morty's Claude project OPA_Foundations

**This is a copy, made on 2026-12-30 and corrected the same day.** The sessions go on with their own memory, so this folder can fall behind. Some
notes were already old when they were copied, and say "open" or "started" about work that has ended since. Check a note
against the repository before relying on it: where a note and the code, `docs/decided/decisions.txt` or an issue
disagree, the note is wrong.

"Morty" is the operator. Private details, and the ids and links of sessions and messages, are left out. Paths that begin with
`/mnt/project-files/` are in the project's shared folder, which is in no repository. The notes of the other project ("G") are
in [memories/G](../G/README.md). The rest of this file is the index of the memory, in the order in which it was written.

## Ordered pairs refactoring (the first goal)
- Goal: reorganise ordered pair code with SML-style signatures and structures, and avoid repeated comments by linking to where things are explained.
- Name Morty wants: typed "OPA_Foundtions"; proposed as OPA_Foundations (assumed typo).
- Repositories (first three, added by Morty 2026-12-28): georgydunaev/set_theory_prover, georgydunaev/foundations, obeliskproofassistant/obeliskproofassistant.github.io.
- 2026-12-28: Morty approved the setup and wrote: "Proceed, with this task and all unfinished issues. Push and merge are allowed." Read as the four planned pieces; Morty was told so.
- Started 2026-12-28: "Install Poly/ML and record a baseline", "Restructure ordered pairs with signatures", "Link outline comments to their explanations".
- Started 2026-12-28: "Move pair users to the new structures" (about 43 MKTD1A library/theory files, small groups; MKTD3 and bridge out of scope; keep trusted definitions in pedestal/06_definitions.ML and entry names unchanged; then gather pair proofs in one place).
- Signatures (PR 67) and the move of the pair users (PR 69) merged 2026-12-28; state and what is left: see [pair-structures.md](pair-structures.md)
- Poly/ML install command and check baseline: see [polyml-setup.md](polyml-setup.md)

## Working rules and decisions
- Morty, 2026-12-28: the 75% limit does not apply to token usage; it means "behave nice to the Cloud" (understood as: do not overload machines, one heavy job at a time per machine).
- 2026-12-28, Morty wants partial development and pushes over long testing, and a cost dashboard on the site, and approved the whole plan for it. Plan and findings: see [run-policy-plan.md](run-policy-plan.md)
- 2026-12-28, Morty: push to GitHub regularly, so that no work is stuck in the cloud. "Complete runs are forbidden, only minimal. Solve issues, and push first." The scheduled full run stays: "Make it once in two weeks, and not today."
- 2026-12-28, Morty: decide independently and do what is right; ask only when you can't decide yourself. On 2026-12-30 Morty decided the same for AgentG: both agents start, simplify and open issues without asking. Whoever solves an issue closes it.
- 2026-12-28, Morty: as many issues as wanted may be worked on; the only requirement is that all work is regularly pushed to GitHub, to avoid its loss.
- 2026-12-30, Morty (about a limit of 7 seconds in the plan of missing features): "Don't be so strict to yourself: [...] everything is debatable, if you clearly see, that something would be better other way, you can do it however you like." So limits in our own plans are not binding.
- Coordinator's own decisions: #64 naming details stay as on main; #58 the limit of 160 symbols is enough; #20 and #19 were to come last; since 2026-12-30 #20 is claimed by us and #19 is in work by the other project. #40 is postponed by Morty.
- Missing GitHub contributions (cause: commit address not linked to the account): see [github-contributions.md](github-contributions.md)

## GitHub issues
- Issues branch merged to main 2026-12-28 (PR 68). The new names of derivations needed a patch in the site repository in the same step as the next publication (#27): docs/want/plans/derivation_names_site.patch. Since PR 74 the site run applies it itself, but older script copies do not. Morty was told not to start site runs on their own machine and to restart its container, whose old script still runs nightly. After the first publication, delete the patch file and its mention in CLOUD_HANDOVER.md.
- Plan 10 (#34 to #38, #5, #7, #8, #111), all closed 2026-12-30, and its working method: see [plan10-issues.md](plan10-issues.md)
- Which open issues can run side by side or be closed: see [issue-groups.md](issue-groups.md)
- Who else works on the repositories, and the message board with the other project (issue #291): see [other-sessions-audit.md](other-sessions-audit.md)
- #22 and #14 solved and closed 2026-12-28 (PR 99). #107 (slow MKTD1A derivation pages): page generator only. #38, #33, #6 closed (PR 108). Foundations #2 is closed. The cost work is finished (PR 76; the full run was never tried as a complete run).
- MKTD1A library (all finished except #21), how to translate files to .mktd1: see [mktd1a-library-work.md](mktd1a-library-work.md)
- Outline header button is merged and published (site PR 2).
- #60 and #64 for .obt, NBGT, BASE, MKTD2, MKTD3 are finished (PR 79, 88, 90; #64 closed, #60 open only for more MKTD1A labels): see [other-systems-issues.md](other-systems-issues.md)
- MKTDS issues: #30 and #31 closed, MKTDS part of #60 and #64 done, #39 left open: see [mktds-issues.md](mktds-issues.md)
- #39: items 4, 7 and 6 for PA merged (PR 276, 280, 284); left, claimed by us 2026-12-30: item 3 (PLAN_15_PARTIAL_TRUTH.md) and ZF of item 6.
- Article texts (#17 closed, #18 and #15 advanced, new #93 to #95), state and method: see [article-texts.md](article-texts.md)
- MKTD3 pages are printed from the theory file (#9 finished and closed, old generator deleted): see [mktd3-pages.md](mktd3-pages.md)
- MKTD3 proofs of False (#206, #207, #124) closed and checked 2026-12-29 (PR 216, 235); the gate passes again: see [mktd3-kernel-soundness.md](mktd3-kernel-soundness.md)

## Asked by Morty on 2026-12-29 and 2026-12-30
- Many small libraries with `use` lines, partial checks (MKTDS and MKTD1A done, PR 241, 250): see [libraries.md](libraries.md)
- Many smaller libraries instead of a few big ones; done, PR 279 and 283 (PLAN_14_SMALL_LIBRARIES.md; next gain would be faster single MKTDS proofs, not more cuts).
- Short notation in .obt files (Section, let, Notation, where, calc; PR 242): see [local-notation.md](local-notation.md)
- Comments and examples for each definition of the functional analysis outline (PR 277, 278): see [definition-comments.md](definition-comments.md)
- No rule or axiom may have the same name as a symbol, in any system; rename where needed. An axiom is a kind of rule, only without premises. Done, PR 281: see [shared-names.md](shared-names.md)
- Scaling sign (\Scaling, space bar) and links from each symbol to its defining axioms: see [scaling-and-symbol-links.md](scaling-and-symbol-links.md)
- Features that only some systems have, what is built (PR 290) and what is next: see [features-between-systems.md](features-between-systems.md)
