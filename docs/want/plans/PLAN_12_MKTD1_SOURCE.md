# PLAN 12: the MKTD1 library as source text (.mktd1)

Design note; GitLab #8480 tracks it. The operator chose a source-level format (2026-12-20): the
outline of MKTD1 links `MKTD1.mktd1` as MKTD3's links `MKTD3.mktd3`, and that file is the source
of the library, written as proofs are written, not printed from the kernel's proof objects.
Builds on `PLAN_8_LEMMA_INPUT.md` (notation and proof steps) and `PLAN_11_THEORY_FILES.md`
(a text file is the source of a theory; SML is the prover).

## Why not a printer

A printer of the checked proofs was tried and gave 95 MB: every step with its whole sequent.
Printed as proof terms with shared formulas it would still be about 14 MB, because the library's
SML helpers (`rw`, `suppose`, `freshAll`, the `law` functions) rebuild a derivation at every call,
and because formulas are built with definitions unfolded and with fresh names. `MKTD3.mktd3` is
small (about 0.6 MB for its library) because it is the source as written: lemmas are cited by
name, repeated patterns are abbreviations (decision `mktd3/no-repetition`), and the kernel
expands nothing the author did not write.

## The language

A `.mktd1` file is read by an untrusted reader; each lemma is checked by the MKTD1 kernel
(`program/mktd1/kernel/`), as `.mktd3` files are checked by `DependentTypeChecker`.

    theory MKTD1;
    use "logic.mktd1";
    section "Conditionals";
    definition IfSet (phi : Fm) (A B : Class) := {z | (phi /\ z in A) \/ (~phi /\ z in B)};
    abbrevFm Small (X : Class) := X set;
    rule eq_sym : (gl |- a = b) ==> (gl |- b = a) := ...;
    lemma if_true_member : forall x y X Y. x in X --> (IF T THEN x ELSE y FI) in (IF T THEN X ELSE Y FI)
    proof
      take x y X Y; assume h : x in X;
      show (IF T THEN x ELSE y FI) = x by if_true;
      ...
    qed;

- Statements in the ASCII notation of `NOTATION.txt`, read by `program/mktd1/ansii_parser.ML`.
- Proof steps are the forward kit of `mktd1/library/seq_kit_base.ML`, one word per kit function
  (`assume`, `take`, `show ... by`, `cases`, `rewrite`, `unfold`), and a lemma is cited by name
  with its instance, `lem_x [A, B, z]`.
- A derived rule (`rule`) is a proof alias (`Thm.alias`): cited by name, shown as one step.
- Definitions and abbreviations stay folded in statements and in steps; the kernel unfolds a
  definition only where a step says `unfold`.

## Budget

The `.mktd1` text of a library file is not longer than the SML file it replaces. A generated
report lists both sizes per file; a file over budget is a sign of unfolding: stop and redesign
(feedback of 2026-12-20), never compress or split.

## Steps

1. The reader and checker for the declarations above and the steps of one short file
   (`mktd1/library/type_conditionals.ML`), with a test that the `.mktd1` file proves the same
   named statements as the SML file.
2. Failure reports in words (PLAN 8, item 3).
3. The files of the library, in the order of `mktd1/library/foundations.ML`; a translated file
   replaces its SML file once the test of step 1 passes for it (deleting the SML file is asked
   for each file).
4. `MKTD1.mktd1`, the files in one text as `MKTD3.mktd3` is written, and the outline link `mktd1`.
