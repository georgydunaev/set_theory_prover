# Execution plan, 2026-11-29

Status: in progress; task creation and baseline setup are not mathematical completion.

## Order and dependencies

1. **ASTRA-07:** reconcile FACTBOOK, calculus specifications and implementation before building
   further arguments on their agreement. The dedicated task owns its report and status.
2. **Binder-context investigation:** examine repeated names in MKTD2 lambda inference
   and the other context extensions. This is a suspected issue, not yet an executed
   counterexample. Compare alpha-renamed terms and their inferred types; test a closed
   example, trace every affected branch, and propose regression cases and repairs.
   Resolve the result before treating ASTRA-02 as evidence about implementation
   preservation. The theorem for the reference calculus remains a separate question.
3. **ASTRA-F01** in `../../foundations/AstraTasks/`: check the dependency chain of
   Levy's argument, especially global choice and ordinal enumeration without union.
   This is a prerequisite for ASTRA-06, not something to assume from its task wording.
4. After reviewing the audit: **ASTRA-01** and **ASTRA-05** produce proposals for
   review; **ASTRA-02**, **ASTRA-03**, and **ASTRA-04** must expose unproved hypotheses
   rather than force the requested theorem to hold.
5. **ASTRA-06** follows the F01 dependency review and available SML validation.
   Keep `UnionSetAx` until the separately authorized retirement step.
6. Remaining book tasks: F02, F04, F03, then F05, as recommended by their README.

## New work prompted by inspection

- **Context capture:** `program/mktd3/dependent_typechecker.ML` stores context types as
  named terms, and `infer` for `Lam` prepends a new binding without renaming the
  context. Investigate whether older declaration types acquire new meanings under
  shadowing. Candidate: nested binders `a:Class`, `b:Class`,
  `p:Id(Class,a,b)`, then another `a:Class`, returning `p`. The existing lambda
  checking repair alone does not establish that inference handles this case.
- **Reproducible local prerequisites:** task instructions reference `/botworkspace`,
  but this checkout is `/home/gdunaev`; `/botworkspace/AGENTS.md` is absent. Do not
  fabricate its rules. Poly/ML and LaTeX were initially absent from PATH. Poly/ML
  5.7.1 was installed locally from Ubuntu packages and its version command succeeds.
  LaTeX builds remain unavailable pending setup. Preserve incomplete task status
  wherever the required build has not run.
- **Regression coverage:** compare the existing kernel gate with the context-capture
  reproduction. A green gate would establish only the checks it actually runs;
  it would not refute a new counterexample or establish mathematical soundness.

## Work ownership

- ASTRA-07: `codex://threads/01a228aa-acfe-7103-a56f-9e71e323791c`
- F01: `codex://threads/01a228aa-c83a-7e92-8bef-23ef54b30bd1`
- Context capture: `codex://threads/01a228ac-dcaa-7521-b216-2b8dc9234492`

Keep these outputs separate. Run at most one large Poly/ML job at a time.
Do not label a source inspection or an unexecuted reproduction machine-checked.

## Baseline check

Command from the prover repository:

```sh
PATH=/home/gdunaev/.local/bin:$PATH bash tools/verify_kernels.sh
```

The initial run's log is `/tmp/astra-baseline-kernel-gate.log`; its result is
pending at the time this plan was created.
