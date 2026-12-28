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
| #60 | Done: the shared list of reasons, the labels of MKTD3 and the glossary. MKTDS has labels too. Open: theory files, NBGT, BASE, more labels in MKTD1 |
| #61 | Done; merged here. Together with it #30 uses the rules of lists |
| #31 | Done: the three articles, with the soundness proof on paper; the format `.mktds` (`program/mktds/mktds_reader.ML`, `library.mktds`, article `mktds_file_syntax.tex`). `tools/build_models.sh --publish` adds the articles to the index pages of the site together with their PDFs (`docs/want/plans/mktds_articles_site.patch`); delete the patch after that |
| #32 | Done, under stated premises on D that steps 4.5 and 4.10 have to supply |
| #59 | Done: expressions, conditions, assignments, the example and the Hoare rules. Global choice enters by `thm_w_type_recursion`. Open: more operators, completeness of the Hoare rules |
| #33 | The question is answered: yes. D1 for `thm_derivable_sequents_closed` is proved in one process in 6.6 minutes with 3.5 GB (PLAN 10, second measurement; `program/experiments/mktd1_proof_codes.ML`). So the size no longer blocks steps 4.6 to 4.10. #35, #34, #36 and #37 are done (`syntax_code_relations.ML`, `syntax_code_contexts.ML`, `syntax_code_axioms.ML`, `syntax_code_provability.ML` in `program/mktd1/library/`). #7, the diagonal lemma, is done too (`syntax_code_diagonal.ML`). Open: #38, then #8. For large theorems the code stands as a constant; that it equals Enc of the formula is written out only below 1000 nodes |
| #12 | First round done: 31 facts are theorems now. Left: 32 facts, listed in `docs/want/mktd1a_local_facts.txt` |
| #64 | Done for MKTD1A (`program/shared/libs/display_name.ML`, decision `systems/display-names`). For the operator to confirm: `A_1` stays an old name (the new form is `A_{1}`), `\Gamma_{1}` is refused, and `\omega`, `\Pi` and four others need a subscript. MKTDS is done too. Open: the theory files and printers of the other systems |
| #11 | Done; 10 small rows stay (4 are statements, 6 are 6 or 7 symbols used twice) |
| #26 | Formulas, LaTeX and links come from the syntax tree (`program/mktd1/site/mktd1_tree_printer.ML`). Open: the handwritten formation rules (two scanners) and part 3, the tables of `symbol_pages.ML` |
| #27 | Done: one mechanism on syntax trees (`program/mktd1/site/derivation_names.ML`), every written derivation is read back (`derivation_reader.ML`); 95.0 MB became 78.5 MB. The site's present JavaScript cannot draw the new data, so `tools/regen_site_detached.sh` applies `docs/want/plans/derivation_names_site.patch` in the commit that publishes the new MKTD1A pages. After that, delete the patch. Open: names with parameters |

## In work (2026-12-28, 15:25 UTC)
- **#7, diagonal lemma:** done. Not run for it: the page export (the next site run does it).
- **#38, the list of T.** `thm_closure_of_the_list` is NOT proved yet. The work is done in pieces of a few minutes: `bash tools/heap_debug.sh save` once, then
  `bash program/experiments/mktd1_closure_list.sh` again and again; each call saves what it proved (`build/heap/closure/`), and the next one goes on from there. When it says
  "left 0": the same with `assemble`. In all 290 pieces of work (107 cited theorems, 183 closed formulas), about an hour of computing.
- **#8** is not started. The bridge axiom needs the two proofs for Q6 and Q7 of PLAN 10 first, read by a second reader.

What is "in work" is in the history only when a commit names its ticket. Otherwise start it again.

- Decided by the operator on 2026-12-27 (comments of the issues): #61 yes, merged from the branch of the other session; #59 yes, done; #40 postponed.
- Decided by the operator on 2026-12-28: #64 yes, for new names only (existing names stay, since a name is part of a statement and of its code). Also: ≠ and ∉ in every system, the parentheses behind a bounded quantifier, the tags set0 and set1 of ClassSum (done).
- Repaired, wait for one real site run: #25.
- Long programmes, not started here: all others.
- Pull request #2 comes from another session; it is not touched here.

## Found on the way, for the operator
1. `stm_semantic_completeness_of_full_theory` and `stm_negation_completeness_of_full_theory` range over all formulas,
   but fail for formulas with free variables, such as x = ∅. The paper on the model now says so; the two statements
   are unchanged. Decide whether they should be restricted to formulas without free variables.
2. A doubt, from reading only: property (ii) in `mktd1_model.tex` (replace Holds(𝒯, ·) by ⊤). `quant_inst_guard` lets
   a body with Holds take a reflective class term. After the replacement the body may be object-level, and then the
   guard refuses the same term. The argument for `thm_loeb` and `thm_second_incompleteness` uses (ii).
