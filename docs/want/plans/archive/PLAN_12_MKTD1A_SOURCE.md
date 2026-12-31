# PLAN 12: the MKTD1A library as source text (.mktd1)

Finished on 2026-12-30 (GitHub #21); what stays in Standard ML, and why, is in the last section. Design note, GitLab #8480. The operator chose a source-level format (2026-12-20): the
outline of MKTD1A links `MKTD1A.mktd1` as MKTD3's links `MKTD3.mktd3`, and that file is the source
of the library, written as proofs are written, not printed from the pedestal's proof objects.
Builds on `../PLAN_8_LEMMA_INPUT.md` (notation and proof steps) and `../PLAN_11_THEORY_FILES.md`
(a text file is the source of a theory; SML is the prover).

## Why not a printer

A printer of the checked proofs was tried and gave 95 MB: every step with its whole sequent.
Printed as proof terms with shared formulas it would still be about 14 MB, because the library's
SML helpers (`rw`, `suppose`, `allE`, the `law` functions) rebuild a derivation at every call,
and because formulas are built with definitions unfolded and with fresh names. `MKTD3.mktd3` is
small (about 0.6 MB for its library) because it is the source as written: lemmas are cited by
name, repeated patterns are abbreviations (decision `mktd3/no-repetition`), and the pedestal
expands nothing the author did not write.

## The language

A `.mktd1` file is read by an untrusted reader; each lemma is checked by the MKTD1A pedestal
(`program/mktd1/pedestal/`), as `.mktd3` files are checked by `DependentTypeChecker`.

    theory MKTD1A;
    use "logic.mktd1";
    section "Conditionals over types";
    abbrevFm Small (X) := X set;
    lemma thm_dependent_conditional_true : forall x y X Y. x in X --> CIF T THEN x ELSE y FI in CIF T THEN X ELSE Y FI
    proof
      take x y X Y; assume h : x in X;
      have e : CIF T THEN x ELSE y FI = x by use (if_true {T} [x, y]) top;
      have t : CIF T THEN X ELSE Y FI = X by use (if_true {T} [X, Y]) top;
      show CIF T THEN x ELSE y FI in CIF T THEN X ELSE Y FI by rewrite [e, t] h;
    qed;

- Statements in the ASCII notation of `NOTATION.txt`, read by `program/mktd1/ansii_parser.ML`.
- Steps: `take`, `assume`, `have ... by`, `show ... by` (the words of PLAN 8; chosen here, open to
  the operator's review); a `have` or `show` may carry its own `proof ... qed`, `note h = J` keeps
  a fact without restating its formula, and `obtain v1 ... vn where h : phi by J` opens an
  existential for the rest of the block (no `take` or `assume` after it). Where the SML file has a helper function, the
  `.mktd1` file has a general fact (`have F : forall x y. ...`), instantiated where it is used. A justification is a word with arguments: a fact, a theorem named in the
  pedestal with its instance (`thm_x [A, B]`), or a procedure, an SML function of the library that
  proves a schema (`use`, `bwd`, `rewrite`, `compr`, `eqSub1`, `eqSub2`, `if_true {phi} [A, B]`, ...), named and never expanded.
- A derived rule (`rule NAME [x y] (h : phi) ... : psi proof ... qed;`) is a proof alias (`Thm.alias`): cited by name, shown as one step.
- Conservative definitions (`definition NAME (x y) : LHS <--> RHS;`, `LHS = RHS;`, or `elem z : z in LHS <--> RHS;`, plus `defAlias`) go through `PedestalDefinitions` and stay folded in statements and in steps; the pedestal unfolds a
  definition only where a step says `unfold`.

The reader is `program/mktd1/theories/mktd1_reader.ML` (invariants in its `.dev.md`); the first file is
`program/mktd1/theories/type_conditionals.mktd1`, tested by `tests/test_mktd1_reader.py`.

## Budget

The `.mktd1` text of a library file is not longer than the SML file it replaces. A generated
report lists both sizes per file; a file over budget is a sign of unfolding: stop and redesign
(feedback of 2026-12-20), never compress or split.

## What stays in Standard ML

A library file stays in Standard ML when its proofs are computed from data; then the program is the shorter and the clearer source, and a
theory file would write out each of its results. These are:

- the steps and rules themselves (`seq_kit*.ML`, `eq_subst.ML`, `def_generators*.ML`, `let_subst.ML`, `epsilon_quantifiers.ML` and the like),
- `tightness_from_union.ML`, which rewrites proof terms,
- `ordered_pairs.ML` and `dunaev_pair_laws.ML`, the structures and signatures of the two kinds of ordered pairs,
- the entries and their formulas (`entries.ML`, `*_formulas.ML`) and the definitions and certificates that a function builds
  (`incompleteness.ML`, `meta_necessitation.ML`, `normal_functions.ML` and the like),
- the files on codes of syntax (`syntax_*.ML`, `derives_*.ML`) that go through the table of the formation
  steps, of the axioms or of the rules: one function proves a lemma for each row, so that a new former of `EncAx` gets its lemmas by itself.
  `syntax_list_connectives.ML` proves the laws of two connectives by one function.

The facts about codes that name single definitions are theory files: `hereditarily_finite_sets.mktd1`, `context_members.mktd1`,
`list_derivations.mktd1`, `list_conjunction.mktd1` and `list_disjunction.mktd1`.
