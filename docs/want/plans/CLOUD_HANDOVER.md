# Handover: work on the open GitHub issues (started 2026-12-27)

For a session, of any account, that continues this work. It needs only `main` and write access to the repository:
the branch `claude/repo-issues-strategy-m91a7v`, where this work began, is merged. Issue numbers are those of GitHub.
Delete this file when the issues in work are closed.

## Set up a container
- `apt-get install -y polyml libpolyml-dev strace`; for the articles also
  `apt-get install -y --no-install-recommends texlive-latex-extra texlive-fonts-recommended texlive-science lmodern`.
- The full gate runs in the cloud: put this repository, `foundations` and `obeliskproofassistant.github.io` side by side.
  Every step has to pass there too. The full site run takes place in the cloud: `tools/full_run_cloud.sh`. It installs Rocq (`coq`). Tests that need CakeML do not run, and the gate names them.
- One large Poly/ML job at a time, with `--maxheap 3300`.

## State
| Issues | State |
|---|---|
| #28 | Done: the texts are gone from the pages, two statements have the condition on free variables, and the paper needs no argument for `thm_loeb` |
| #41, #42, #43 | Done and reviewed; all changed articles compile |
| #44, #45 | Done and reviewed; all changed articles compile |
| #62 | Done and reviewed: `compile.obt` refuses the same left sides as `./obelisk extract`. The tests of theory files pass |
| #46 to #57 | Done and reviewed; the changed articles compile. The sources of HiObTT, CuAgda, ISABELLE and Metamath were searched, not read in full |
| #63 | Done: recursion and ordinal arithmetic are done without choice; global choice is behind 117 named theorems instead of 331, and no statement changed. Cofinality is defined, and the consequences of the inequality of Koenig are theorems (`cardinal_cofinality_laws.ML`) |
| #30 | Done: a scheme that uses a scheme derives the conditions of the used one (`program/mktds/mktds_schemes.ML`; decision `mktds/regress` extended); one metalemma for all conditions, shared parts of proofs, and metalemmas with metavariables (`program/mktds/mktds_side_conditions.ML`) |
| #60 | Done: the shared list of reasons, the labels of MKTD3 and the glossary. MKTDS has labels too. Theory files, NBGT and BASE too (PR 79). MKTD1A has labels for the definitions of the W-types, the M-types, the disjoint sum and the ordinal operations, and for theorems that another one replaces |
| #61 | Done; merged here. Together with it #30 uses the rules of lists |
| #31 | Done: the three articles, with the soundness proof on paper; the format `.mktds` (`program/mktds/mktds_reader.ML`, `library.mktds`, article `mktds_file_syntax.tex`). `tools/build_models.sh --publish` adds the articles to the index pages of the site together with their PDFs (`docs/want/plans/mktds_articles_site.patch`); delete the patch after that |
| #32 | Done, under stated premises on D that steps 4.5 and 4.10 have to supply |
| #59 | Done: expressions, conditions, assignments, the example and the Hoare rules. Global choice enters by `thm_w_type_recursion`. Open: more operators, completeness of the Hoare rules |
| #33 to #38, #7 | Done: PLAN 10, section 5, with the figures |
| #12 | Done: the general facts are named lemmas, proved once. Three local functions stay, with the reasons in `docs/want/mktd1a_local_facts.txt` |
| #64 | Done for MKTD1A (`program/shared/libs/display_name.ML`, decision `systems/display-names`). Settled (see Decisions): `A_1` stays an old name (the new form is `A_{1}`), `\Gamma_{1}` is refused, and `\omega`, `\Pi` and four others need a subscript. MKTDS is done too. Theory files, NBGT, BASE and MKTD3 too (PR 79, 88, 90); closed |
| #11 | Done; 10 small rows stay (4 are statements, 6 are 6 or 7 symbols used twice) |
| #26 | Done: formulas, LaTeX, links and the formation rules come from syntax trees (`program/mktd1/site/mktd1_tree_printer.ML`); the symbol pages take their data from one table with a row for each symbol (`program/mktd1/site/symbol_ontology_registry.ML`) |
| #27 | Done: one mechanism on syntax trees (`program/mktd1/site/derivation_names.ML`), every written derivation is read back (`derivation_reader.ML`); 95.0 MB became 78.5 MB. The site's JavaScript reads the old and the new form of the data (website PR 15). Open: names with parameters |

## State of 2026-12-28, 15:36 UTC
The operator asked to push everything and to start no new work; work under way goes on. This section says what is open and how to go on.

### Open branches of set_theory_prover with unfinished work
| Branch | Issues | State | Left to do | Checks |
|---|---|---|---|---|
| `claude/project-thread-7usxi3` | #111 | The premise of `thm_loeb` for one list | Program on main: `mktd1_loeb_second_list.sh` (the proofs from the list, in stored pieces; then `assemble`). The list is made in 3 minutes (4.1 million nodes, 2,186 definitions and axioms); the first piece, with the largest theorem, takes 7 minutes. Two tables of finished proofs that held most of the memory are gone. On 2026-12-29 four pieces (127 of 11,632 theorems, 36 minutes, a state of 2.6 GB) went through; in the fifth one theorem ran out of memory on a machine of 16 GB. Since then the translation names each part of 30 steps or more and forgets the shorter ones; the theorem is `thm_derives_substitution_pairs` with 359,000 nodes, and since 2026-12-30 it goes through (19 minutes, 10 GB). The heap limit counts without the loaded state: set `H` to about 12500 minus the size of the state in MB. The assembly was tried on a small part only. The other program for the same result, `mktd1_loeb_list.ML`, had no state after 9 minutes and 9.5 GB. |

`develop` (2023, 9 commits not on main, 2656 behind) is old work of the operator and was left alone. All other branches of set_theory_prover are fully merged and can be
deleted: `claude/issues-40-59-61-64-decision-xffhay`, `claude/project-thread-` with `4e0vrp`, `oyh1jr`, `3ahs8e`, `172yv9`, `ickxtt`, `pmhzk0`, `qc9qks`, `s11zxc`, `xreevj`,
`claude/repo-issues-strategy-m91a7v`, `claude/8462-jacobian`, `detailed-math-programming-tickets-dd4b9`, `worktree-obt-audit-8489`.

**foundations:** no open pull request. Two old branches have one commit each that is not on main: `fix/thm-right-in-sound-citation` (15 December 2026: citations of
`thm_right_in_sound` and `thm_size_limitation`; not examined) and `release1` (2024, PDFs). Fully merged: `claude/project-thread-u55hxe`, `rev-book`, `sprint-papers-sets`,
`work-hierarchy`, `work-short`, `worktree-rocq-lean-names`.

**obeliskproofassistant.github.io:** no open pull request; every branch is fully merged: `claude/project-thread-3ahs8e`, `claude/project-thread-kjuthz`, `formula-signs-check`, `outline-html-download`,
`outline-obt`, `outline-position`, `remove-web-prover`, `six-sections`, `sprint-papers-sets`, `worktree-repl-console`, `worktree-rocq-lean`, `worktree-win98-scrollbar`, `zfct-outline`.

**Just finished:** #13 and #10 (PR 81, merged 15:31 UTC, closed). `--changed` passed on the branch at c709cdf4; it was not repeated on the merge with PR 82 and 83, nor was
the library checked as a whole as theory files or rendered. If `--changed` fails on main, look there first.

### #38, #33 (done) and what follows
- `thm_closure_of_the_list` and `thm_provable_is_provable_from_list` are proved (PLAN 10, row 4.10 and the third measurement). The proof is not in the library: it takes about three minutes in one piece and 11 GB of
  memory. To repeat it: `bash tools/heap_debug.sh save` once, `CLOSURE_MAXHEAP=11000 bash program/experiments/mktd1_closure_list.sh 200` until it says "left 0", then the same with `assemble`. The stored pieces (3 GB) are only on the disk of the container.
- **#8** and **#28** are done: PLAN 10, step 6, and the decision `mktd1/no-bridge`. What is left is **#111**, the premise `DerivesLoebSteps(l, k)` for one list.
- Not run for #7: the page export of MKTD1A (the next site run does it).

### Open issues without a branch
- #4 is done (2026-12-29): `EEval`, `CF` and `CondFm` are deleted, `⟦𝛗⟧` is the only way down one metalevel.
- Not started: #39, #18, #17, #15, #9 (needs a render of MKTD3 and the removal of the old generator). #29 is done. #21 goes on file by file: the files named on the issue are done, `cardinal_regular` the last; the other SML files of the library are larger (sizes: `docs/generated/MKTD1A_SOURCE_SIZES.txt`).
- Partly done, see the table above: #27 (open until the first publication of the site).
- Order that avoids conflicts: the MKTD1A library (#21) in one thread at a time; #3 and #4; #17 before #18 and #15.

### Decisions
Of the operator, 2026-12-27: #61 yes (done), #59 yes (done), #40 postponed.
Of the operator, 2026-12-28:
- #64 yes, for new names only: existing names stay, since a name is part of a statement and of its code. Also ≠ and ∉ in every system, the parentheses behind a bounded quantifier, the tags set0 and set1 of ClassSum (done).
- Complete runs are forbidden, only minimal checks; push first. The scheduled full run is every second Monday between 03:00 and 05:00 in the cloud, first on 4 January 2027. It has never been tried as a whole.
  Tried in parts on 28 December, on local copies: the start script, the site run and the PDF lane with two small systems and three steps of the gate, and one export of all systems
  (10 minutes). Not tried: the full gate beside the export, and all texts. The scheduled task was created on that day.
- Sessions decide themselves and ask only when they cannot. Whoever solves an issue closes it.
- The outline's header button starts with the buttons shown everywhere (site PR 2, merged).
- #40 stays postponed.

Of the coordinating Claude session, not of the operator: the three naming details of #64 stay as on main (`A_1` is an old name, `\Gamma_{1}` is refused, `\omega`, `\Pi` and four others need a
subscript); for #58 the limit of 160 symbols is enough; #19 and #20 come last.

## Found on the way, for the operator
1. The next full run will report statements above the limit of 160 symbols: in MKTD3 `dp_projection`,
   `PartialOrder`, `Equivalence`, `w_rec_computation` and `w_ind_computation` (166 to 198). They have to be split; the pages are published all the same.
2. Settled (#28, #8): `stm_semantic_completeness_of_full_theory` and `stm_negation_completeness_of_full_theory` are stated for formulas without free
   variables, and `thm_loeb` and `thm_second_incompleteness` are theorems about codes, so the model paper no longer needs its property (ii).
