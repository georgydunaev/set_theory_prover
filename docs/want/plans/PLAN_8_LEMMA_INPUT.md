# PLAN 8: how a mathematician states and checks a lemma (design note, input side)

GitLab #8122; aim A and goal 6 of `GOALS.txt`. Design only: nothing here is built yet. Written
2026-12-05, after D1 (`PLAN_7_QUOTED_SEQUENT.md`); the axiom list (#8114) is still open and does
not change the input side. For the operator's review.

## What exists today

- **Statements** are SML values (`Truth.Expression`) built with constructors (`Fora`, `Impl`,
  `In`, `EIf`, ...). A reader must know the AST to state anything.
- **Proofs** are SML programs in the forward style of `mktd1/library/seq_kit_base.ML`: `hyp`, `andI`,
  `impI`, `allI`, `subI`, `eqI`, `use`, `cases` (see `mktd1/library/kuratowski_injectivity.ML` for a
  short one). Backward tactics exist (`mktd1/tactics/08_tactics.ML`: `ImplR_tac`, `ForaR_tac`, ...) but
  no library proof uses them.
- **Failures** are SML exceptions with kernel-internal text, e.g.
  `IfDef: the member variable z must not occur free in phi, A or B` or `dest_iff`.
- **A parser** for the ASCII notation exists: `program/mktd1/ansii_parser.ML` ("ANSII" is a historical
  misspelling of ASCII; rename it in a commit of its own). It reads formulas and class terms with
  whitespace-delimited ` in `, Class as the default type, and checks alpha-equivalence.
- **MKTD3** has a front end for `.mktd3` files (`nbg_kernel_bridge.ML`, untrusted, both statement and
  proof go through `DependentTypeChecker`); its priority is low (M7).
- The site's web REPL is a JavaScript preview, not the kernel.

## Proposal

1. **Input notation.** A lemma file states each lemma in the ASCII form of `NOTATION.txt`, one
   per block, read by `mktd1/ansii_parser.ML`; the Unicode form is accepted and normalised to ASCII.
   Every statement is echoed back in the site's Unicode display before checking, so the reader
   sees how it was understood.

       lemma if_true_member:
         forall x y X Y. x in X --> (IF T THEN x ELSE y FI) in (IF T THEN X ELSE Y FI)

2. **Proof steps.** Steps are written in mathematical words that map one to one onto the kit:
   `assume`, `show ... by <entry or step>`, `cases phi`, `take x`, `let x be arbitrary`,
   `by extensionality`, `unfold <definition>`. Each step is a kit call; a proof is a list of
   steps, checked in order. Backward tactics are not offered first: forward steps are what
   the library already uses and what a paper proof reads like.

3. **Failure reports.** A failed step reports, in words, the goal it was asked to show, the
   facts available, and which condition failed, with the formulas printed in the site's
   notation. Each kernel `ERROR` string gets a reader-facing sentence kept next to it
   (one table, in the spirit of principle 7), e.g. "the variable z is free in phi, so z cannot
   name the members of the conditional; choose another letter". Exceptions such as `dest_iff`
   become "this step expects an equivalence, but the fact is <formula>".

4. **Interactive session.** A session runs the real kernel: Poly/ML with the MKTD1 library
   loaded once (a saved state, about 6 minutes to build, then seconds to start), reading lemma
   blocks from standard input and answering with the echo, the result of each step, and
   `checked` or the failure report. The site may later call such a session on a server; the
   JavaScript preview stays a preview and says so.

## First experiment

One reader from outside the project, who knows set theory but not SML, gets a one-page sheet of
the notation and step words, and is asked to state and prove "if x is in X, then
IF T THEN x ELSE y FI is in IF T THEN X ELSE Y FI" (3.24, first half). The operator types the
steps into the session for them if needed. Record where they stop and what the failure report
told them; that decides which step words and messages come first.
