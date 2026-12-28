# Handover: work on the open GitHub issues (started 2026-12-27)

For a session, of any account, that continues this work. It needs only `main` and write access to the repository:
the branch `claude/repo-issues-strategy-m91a7v`, where this work began, is merged. Issue numbers are those of GitHub.
Delete this file when the issues in work are closed.

## Set up a container
- `apt-get install -y polyml libpolyml-dev strace`; for the articles also
  `apt-get install -y --no-install-recommends texlive-latex-extra texlive-fonts-recommended texlive-science lmodern`.
- The full gate runs in the cloud: put this repository, `foundations` and `obeliskproofassistant.github.io` side by side.
  Every step has to pass there too. The full site run takes place in the cloud: `tools/full_run_cloud.sh`. Tests that need Rocq or CakeML are skipped.
- One large Poly/ML job at a time, with `--maxheap 3300`.

## State
| Issues | State |
|---|---|
| #28 | Committed here. The paper compiles and the light tests pass. The full load of MKTD1A passes. Not checked yet: a run of the page generator. |
| #41, #42, #43 | Done and reviewed; all changed articles compile |
| #44, #45 | Done and reviewed; all changed articles compile |
| #62 | Done and reviewed: `compile.obt` refuses the same left sides as `./obelisk extract`. The tests of theory files pass |
| #46 to #57 | Done and reviewed; the changed articles compile. The sources of HiObTT, CuAgda, ISABELLE and Metamath were searched, not read in full |
| #63 | Recursion and ordinal arithmetic are done without choice; global choice is behind 117 named theorems instead of 331, and no statement changed. Cofinality is defined. Open: the consequences of the inequality of Koenig |
| #30 | Done: a scheme that uses a scheme derives the conditions of the used one (`program/mktds/mktds_schemes.ML`; decision `mktds/regress` extended); one metalemma for all conditions, shared parts of proofs, and metalemmas with metavariables (`program/mktds/mktds_side_conditions.ML`) |
| #60 | Done: the shared list of reasons, the labels of MKTD3 and the glossary. MKTDS has labels too. Theory files, NBGT and BASE too (PR 79). Open: the points of PR 79 below, more labels in MKTD1 |
| #61 | Done; merged here. Together with it #30 uses the rules of lists |
| #31 | Done: the three articles, with the soundness proof on paper; the format `.mktds` (`program/mktds/mktds_reader.ML`, `library.mktds`, article `mktds_file_syntax.tex`). `tools/build_models.sh --publish` adds the articles to the index pages of the site together with their PDFs (`docs/want/plans/mktds_articles_site.patch`); delete the patch after that |
| #32 | Done, under stated premises on D that steps 4.5 and 4.10 have to supply |
| #59 | Done: expressions, conditions, assignments, the example and the Hoare rules. Global choice enters by `thm_w_type_recursion`. Open: more operators, completeness of the Hoare rules |
| #33 | The question is answered: yes. D1 for `thm_derivable_sequents_closed` is proved in one process in 6.6 minutes with 3.5 GB (PLAN 10, second measurement; `program/experiments/mktd1_proof_codes.ML`). So the size no longer blocks steps 4.6 to 4.10. #35, #34, #36 and #37 are done (`syntax_code_relations.ML`, `syntax_code_contexts.ML`, `syntax_code_axioms.ML`, `syntax_code_provability.ML` in `program/mktd1/library/`). #7, the diagonal lemma, is done too (`syntax_code_diagonal.ML`). Open: #38, then #8. For large theorems the code stands as a constant; that it equals Enc of the formula is written out only below 1000 nodes |
| #12 | First round done: 31 facts are theorems now. Left: 32 facts, listed in `docs/want/mktd1a_local_facts.txt` |
| #64 | Done for MKTD1A (`program/shared/libs/display_name.ML`, decision `systems/display-names`). Settled (see Decisions): `A_1` stays an old name (the new form is `A_{1}`), `\Gamma_{1}` is refused, and `\omega`, `\Pi` and four others need a subscript. MKTDS is done too. Theory files, NBGT, BASE and MKTD3 pages too (PR 79). Open: the points of PR 79 below |
| #11 | Done; 10 small rows stay (4 are statements, 6 are 6 or 7 symbols used twice) |
| #26 | Formulas, LaTeX and links come from the syntax tree (`program/mktd1/site/mktd1_tree_printer.ML`). Open: the handwritten formation rules (two scanners) and part 3, the tables of `symbol_pages.ML` |
| #27 | Done: one mechanism on syntax trees (`program/mktd1/site/derivation_names.ML`), every written derivation is read back (`derivation_reader.ML`); 95.0 MB became 78.5 MB. The site's present JavaScript cannot draw the new data, so `tools/regen_site_detached.sh` applies `docs/want/plans/derivation_names_site.patch` in the commit that publishes the new MKTD1A pages. After that, delete the patch. Open: names with parameters |

## The stop of 2026-12-28, 15:30 UTC
The operator stopped all work: everything unfinished is pushed, nothing new was started. This section says how to go on.

### Open branches of set_theory_prover with unfinished work
| Branch | Issues | State | Left to do | Checks |
|---|---|---|---|---|
| `claude/project-thread-il82xh` | #38, #33 | See below; merged to main with this text, so main has all of it | See below | `--changed` passed on the commit of PR 82, with the MKTD1A library. The experiment files of #38 are not a part of any gate step |

`develop` (2023, 9 commits not on main, 2656 behind) is old work of the operator and was left alone. All other branches of set_theory_prover are fully merged and can be
deleted: `claude/issues-40-59-61-64-decision-xffhay`, `claude/project-thread-` with `4e0vrp`, `oyh1jr`, `3ahs8e`, `172yv9`, `ickxtt`, `pmhzk0`, `qc9qks`, `s11zxc`, `xreevj`,
`claude/repo-issues-strategy-m91a7v`, `claude/8462-jacobian`, `detailed-math-programming-tickets-dd4b9`, `worktree-obt-audit-8489`.

**foundations:** no open pull request. Two old branches have one commit each that is not on main: `fix/thm-right-in-sound-citation` (15 December 2026: citations of
`thm_right_in_sound` and `thm_size_limitation`; not examined) and `release1` (2024, PDFs). Fully merged: `claude/project-thread-u55hxe`, `rev-book`, `sprint-papers-sets`,
`work-hierarchy`, `work-short`, `worktree-rocq-lean-names`.

**obeliskproofassistant.github.io:** no open pull request; every branch is fully merged: `claude/project-thread-3ahs8e`, `claude/project-thread-kjuthz`, `formula-signs-check`, `outline-html-download`,
`outline-obt`, `outline-position`, `remove-web-prover`, `six-sections`, `sprint-papers-sets`, `worktree-repl-console`, `worktree-rocq-lean`, `worktree-win98-scrollbar`, `zfct-outline`.

**Finished at the stop:** #13 and #10 (PR 81, merged 15:31 UTC, closed). `--changed` passed on the branch at c709cdf4; it was not repeated on the merge with PR 82 and 83, nor was
the library checked as a whole as theory files or rendered. If `--changed` fails on main, look there first.

### PR 79 (#60, #64): merged by the operator at 15:34 UTC with open points
**Gate step 5c fails on main** until point 1 is repaired; the repair waits for the operator's word.
1. `tests/test_unicode_in_source.py` refuses the two character escapes `first`, `last` in `program/shared/libs/marked_names.ML`: name them in `unicodedefs.ML` or write them another way.
2. In `docs/decided/decisions.txt` the rows systems/discouraged-usage and systems/display-names now hold their text twice, once from each side of the merge. Keep the first paragraph of each and
   add to it what only the second one says: that MKTDS has labels and only the proofs in `library.mktds` record what they cite; that the formulas of `.mktds` files accept the new names.
3. The MKTD2 pages do not show the label of `DOPair`: `labels ()` in `program/mktd3/site/dependent_html_common.ML` filters with `is_shown`, which knows records but not constants.
4. Not run: `--changed` on main after the merge, the gate for the NBGT, BASE and MKTD3 parts, `test_obt`, `test_obt_fixpoint`, `test_obt_programs`. On bb589926 (theory files only) `--changed` was stopped in step 5j; the
   finished steps passed except 5c. Passed alone: the tests of the type checker, labels and file syntaxes, and of the NBGT and BASE pedestals. Rendered to a scratch folder: MKTD2 is unchanged, NBGT, BASE and MKTD3 differ only by the labels.
5. Then close #64. #60 stays open for more MKTD1A labels. The `.mktd3` reader does not accept the new names yet.

### #38, the list of T: how to go on
- Not proved yet: `thm_closure_of_the_list` and `thm_provable_is_provable_from_list`. The program is written; its last part `assemble` has never been executed.
- `bash tools/heap_debug.sh save` once, then `bash program/experiments/mktd1_closure_list.sh 150` again and again. Each call saves what it proved in `build/heap/closure/`, and the
  next one goes on from there. When it says "left 0": the same with `assemble`. There are 290 pieces of work: 107 cited theorems, then 183 closed formulas.
- The states existed only on the disk of the container: the first 30 pieces of work take about three minutes to prove again, so they were not kept.
- Saving takes seconds only with `program/experiments/save_child_quickly.ML`, which the script loads (the reason is written there).
- To watch: the state for the first 95 seconds of proving has 447 MB, but the one for the first 30 seconds 142 MB. An earlier run needed 3.9 GB for the 107 cited theorems and 40 formulas (987 s).
  If memory runs out, empty the tables `memo`, `schemas` and `instances` of `mktd1_proof_codes_translation.ML` after each named theorem: they are only caches.
- After that: #33 (for a theorem of 1000 proof nodes or more, state the result with the code that `Enc` gives, not with a constant), `DerivesDiagonalSteps` for the same list
  (the premise of `thm_diagonal_lemma`, #7), then #6.
- **#8** is not started. The bridge axiom needs the two proofs for Q6 and Q7 of PLAN 10 first, read by a second reader. The open parts of #28 belong to it. Then #5.
- Not run for #7: the page export of MKTD1A (the next site run does it). The new statements were measured on their printed form: at most 143 symbols.

### Open issues without a branch
- Not started: #39, #29, #21, #18, #17, #15, #3, #4, #22, #14, #9 (needs a render of MKTD3 and the removal of the old generator). #12 and #63 have parts on main (table above), and the rest is not started.
- Partly done, see the table above: #26, #27 (open until the first publication of the site), #28, #33.
- #58: `tools/theorem_size_median.py` stops with KeyError 'MKTD1B' on the published data.
- Order that avoids conflicts: the MKTD1A library (#12, #29, #63, labels of #60, then #21) in one thread at a time; #3 and #4 after #8; #17 before #18 and #15.

### #26, the rest: read, nothing changed, no branch
1. `written_rule_html` in `program/mktd1/site/symbol_pages.ML` passes the text of a formation rule to `linkify_unicode_html_base` and `linkify_ansii_html_base` (`mktd1_linked_text.ML`), and is the only caller of these two scanners.
2. `symbol_ontology_registry.ML` has two tables of handwritten texts, `raw_pedestal_metadata` (130 symbols) and `raw_formation_rule_info` (121); `lookup_symbol_spec` makes its record from them. `formation_rule_index` (18 rules) is still in `symbol_pages.ML`.

Proposed, not tried: write each rule as premises and a conclusion built from pedestal trees, print it with `TreePrinter.capture` and the marks RuleOpen, RuleComma, RuleBar, RuleClose as `rule_text` in `mktd1_entry_data.ML` does,
and show it with `render_captured`. Notation without a tree (Pi, the type arrow, simple_if) gets its marks from `TreePrinter.sign` and `part`. Then one table with one row per symbol, and delete the scanners. Keep `ansi_to_html`,
`unicode_str_to_ansii`, `word_to_ansii` and `unicode_op_to_ansii`, which others use. `tests/test_ansii_parser.py` and `tools/check_symbol_ctors.py` read these files. Expect small differences in the text of the rules, such as (x:Class) for (x : Class);
explain them in the issue. No test or gate ran, and there is no page export to compare with yet.

### Decisions
Of the operator, 2026-12-27: #61 yes (done), #59 yes (done), #40 postponed.
Of the operator, 2026-12-28:
- #64 yes, for new names only: existing names stay, since a name is part of a statement and of its code. Also ≠ and ∉ in every system, the parentheses behind a bounded quantifier, the tags set0 and set1 of ClassSum (done).
- Complete runs are forbidden, only minimal checks; push first. The scheduled full run is every second Sunday at 02:00 in the cloud, first on 3 January 2027. It has never been tried as a whole.
- Sessions decide themselves and ask only when they cannot. Whoever solves an issue closes it.
- The outline's header button starts with the buttons shown everywhere (site PR 2, merged).
- #40 stays postponed.

Of the coordinating Claude session, not of the operator: the three naming details of #64 stay as on main (`A_1` is an old name, `\Gamma_{1}` is refused, `\omega`, `\Pi` and four others need a
subscript); for #58 the limit of 160 symbols is enough; #19 and #20 come last.

## Found on the way, for the operator
1. `stm_semantic_completeness_of_full_theory` and `stm_negation_completeness_of_full_theory` range over all formulas,
   but fail for formulas with free variables, such as x = ∅. The paper on the model now says so; the two statements
   are unchanged. Decide whether they should be restricted to formulas without free variables.
2. A doubt, from reading only: property (ii) in `mktd1_model.tex` (replace Holds(𝒯, ·) by ⊤). `quant_inst_guard` lets
   a body with Holds take a reflective class term. After the replacement the body may be object-level, and then the
   guard refuses the same term. The argument for `thm_loeb` and `thm_second_incompleteness` uses (ii).
