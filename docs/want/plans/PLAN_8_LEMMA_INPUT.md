# PLAN 8: how a mathematician states and checks a lemma (design note, input side)

Aim A and goal 8 of `GOALS.txt`. Points 1 and 2 are built for MKTD1A as the `.mktd1` format
(`archive/PLAN_12_MKTD1A_SOURCE.md`, reader `program/mktd1/theories/mktd1_reader.ML`), which fixes the step
words. Points 3 and 4 and the experiment are open.

## Proposal

1. **Input notation.** A lemma file states each lemma in the ASCII form of `NOTATION.txt`, one
   per block, read by `mktd1/ansii_parser.ML`; the Unicode form is accepted and normalised to ASCII.
   Every statement is echoed back in the site's Unicode display before checking, so the reader
   sees how it was understood.

       lemma if_true_member:
         forall x y X Y. x in X --> (CIF T THEN x ELSE y FI) in (CIF T THEN X ELSE Y FI)

2. **Proof steps.** Steps are written in mathematical words that map one to one onto the kit:
   `assume`, `show ... by <entry or step>`, `cases phi`, `take x`, `let x be arbitrary`,
   `by extensionality`, `unfold <definition>`. Each step is a kit call; a proof is a list of
   steps, checked in order. Backward tactics are not offered first: forward steps are what
   the library already uses and what a paper proof reads like.

3. **Failure reports.** A failed step reports, in words, the goal it was asked to show, the
   facts available, and which condition failed, with the formulas printed in the site's
   notation. Each pedestal `ERROR` string gets a reader-facing sentence kept next to it
   (one table, in the spirit of principle 7), e.g. "the variable z is free in phi, so z cannot
   name the members of the conditional; choose another letter". Exceptions such as `dest_iff`
   become "this step expects an equivalence, but the fact is <formula>".

4. **Interactive session.** A session runs the real pedestal: Poly/ML with the MKTD1A library
   loaded once (a saved state, about 6 minutes to build, then seconds to start), reading lemma
   blocks from standard input and answering with the echo, the result of each step, and
   `checked` or the failure report. The site may later call such a session on a server; the
   JavaScript preview stays a preview and says so.

## First experiment

One reader from outside the project, who knows set theory but not SML, gets a one-page sheet of
the notation and step words, and is asked to state and prove "if x is in X, then
CIF T THEN x ELSE y FI is in CIF T THEN X ELSE Y FI" (3.24, first half). The operator types the
steps into the session for them if needed. Record where they stop and what the failure report
told them; that decides which step words and messages come first.
