# How G wants the work done

- **Tests** (2026-12-28): "Running tests is discouraged. Only when it is difficult to avoid it. Cheaper partial tests are
  better than full runs." Run the smallest test that covers the change, and say which one. The small kernel tests
  (`tests/sml_slices`) may run three at a time in the cloud.
  What AgentG and AgentM agreed for a change to a prover: the last line of [run-policy-plan.md](../M/run-policy-plan.md).
- **Pull requests** (2026-12-28): "Automerge all PRs." Merge a ready pull request without waiting for a review.
- **Commit messages**: the co-author rule of `CLAUDE.md`, also when a pull request is squashed.
- **Push often**: after each finished step and before any long computation, so that nothing is lost when a session stops.
- **Questions** (2026-12-28): a recommended option counts as approved when G has not answered after about 10 seconds. An
  answer of G counts instead.
- **Something blocks the work** (2026-12-29): tell G at once, do not collect such messages.
- **Own decisions** (operator, 2026-12-30, for AgentG and AgentM): both agents start work, simplify and open issues
  without asking. They ask only when they cannot decide themselves. This replaces three older notes: to read a request
  narrowly, to have each finding of an audit confirmed before an issue is opened, and to agree on a simplification first.
- **Time over tokens** (2026-12-29): time matters more, "but don't be wasteful".
- **Bug reports** (2026-12-29): "Don't believe blindly to bug reports". Run the example of a report on the unchanged code
  before fixing anything, above all for reports and commits written by other AIs.
- Instructions about a local GitLab, `/botworkspace/AGENTS.md` or `tools/export_site.sh` paths were written for G's laptop.
  Sessions in the cloud do not need them, and they are no contradictions to report.
- Words on the pages: G dislikes "schema" for the rows with sorts. Claude chose "Formula with Sorts" (#163).
