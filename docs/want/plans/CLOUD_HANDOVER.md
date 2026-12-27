# Handover: work on the open GitHub issues (started 2026-12-27)

For a session, of any account, that continues this work. It needs only this branch,
`claude/repo-issues-strategy-m91a7v`, and write access to the repository. Issue numbers are those of GitHub.
Delete this file before the branch is merged.

## Set up a container
- `apt-get install -y polyml libpolyml-dev`; for the articles also
  `apt-get install -y --no-install-recommends texlive-latex-extra texlive-fonts-recommended texlive-science lmodern`.
- `/botworkspace/AGENTS.md`, the site repository and GitLab are not reachable from the cloud. So the full gate and the
  site run were not done there; they are to be run on the operator's machine before a merge.
- At most 3 agents and 2 Poly/ML jobs at once, each job with `--maxheap 3300` (operator: stay below 75% of every limit).

## State
| Issues | State |
|---|---|
| #28 | Committed here. The paper compiles and the light tests pass. The full load of MKTD1A passes. Not checked yet: a run of the page generator. |
| #41, #42, #43 | Done and reviewed; all changed articles compile |
| #44, #45 | Done and reviewed; all changed articles compile |
| #62 | In work: the two missing checks of left sides in `obt_type_checker.obt` |
| #46 to #57 | Done and reviewed; the changed articles compile. The sources of HiObTT, CuAgda, ISABELLE and Metamath were searched, not read in full |
| #63 | In work: recursion without choice |
| #60 | In work: labels "usage discouraged" in the other systems |

What is "in work" is on this branch only when a commit names its ticket. Otherwise start it again.

- Wait for a decision of the operator: #40, #59, #61, #64.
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
