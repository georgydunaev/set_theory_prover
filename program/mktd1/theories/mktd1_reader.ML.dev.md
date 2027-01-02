# mktd1_reader.ML: the .mktd1 files (PLAN 12)

The MKTD1A library as source text, as `.mktd3` is for MKTD3 (decision of 2026-12-20, #8480,
`docs/want/plans/archive/PLAN_12_MKTD1A_SOURCE.md`). The files are listed with their sizes in
`docs/generated/MKTD1A_SOURCE_SIZES.txt` (`tools/mktd1_source_sizes.py`).

## Your own files

`./obelisk check FILE.mktd1` reads a file outside the library, with the whole library loaded (`tools/mktd1_check.sh`).
`tools/error_messages.py` explains the messages of `Mktd1Error` in words; it recognises them by their wording and by the
lines `expected:`, `found:`, `rule:`, `fact:`, so a changed message is changed there, too (`tests/test_error_messages.py`).
Tutorial: `docs/explain/tutorials/mktd1_proofs_tutorial.tex`.

After a refusal, `placeText` adds what is known at the step (`known NAME: FORMULA`) and what is left to show (`to show:`). `place` holds
this for the step in work; `block` and `branches` set it. Formulas in messages are written by `readable`, which reads its text again.

`./obelisk session [FILE.mktd1]` reads a proof step by step (`mktd1_session.ML` here, `tools/mktd1_session.py` for the
dialogue). It runs the unfinished proof from its beginning at each step; `ended` in `place` tells a proof that goes on from a wrong one.
`mktd1_session.ML` is loaded after the saved state, so a change of it does not make that state stale (`tools/heap_debug.sh`).

## Invariants

- The reader is not trusted. Every theorem it returns is built by the forward kit
  (`mktd1/library/seq_kit_base.ML`) and the pedestal (`Thm`); a `have` or `show` whose justification
  proves another formula, and a lemma whose steps prove another statement, are refused.
- A lemma is checked as written, and so is a `have` or `show` with its own `proof ... qed` (a
  block): `take` closes with `allI`, `assume` is discharged with `impI` in reverse order, the last
  step is `show`; a block discharges only its own hypotheses, in the context of the enclosing one.
  `assume h k;` and `show by J;` take their formulas from the statement of the block; write `show FORMULA by J;` where the
  statement is too far above to be remembered. `obtain v where h by J;` keeps the formula that J gives. A block ends with
  `show`, or with `cases J;` or `parts;` and their branches. `take` comes before `assume` in a block. A fact keeps only the
  hypotheses it was proved from; a rule adds the others when two premises need the same context, so
  no step is spent on adding a hypothesis that is never used. The facts of a block are local to it. `note h = J` keeps the formula that J proves.
  `obtain v1 ... vn where h : FORMULA by J` opens an existential (`exE_as`) at `v1 ... vn` and runs
  the rest of the block with `h` as a hypothesis; no `take` or `assume` may follow it.
- A checked lemma is named in the pedestal (`DefGen.verify`), so a later lemma cites it by name.
- The reader is part of the library chain (`mktd1/library/foundations.ML`): it is loaded after
  `mktd1/library/seq_kit.ML` and `mktd1/ansii_parser.ML`, and `CheckSelection.readTheoryIfNeeded` reads a
  translated file at the place of its SML file, skipped like `CheckSelection.useIfNeeded` after the
  file named by `OBELISK_CHECK_UPTO`. `foundations.ML` names the reader only through
  `CheckSelection.theoryReader`, which the reader sets, so a chain stopped before the reader compiles.
  `Mktd1Reader.chain` lists the files read, in chain order; the MKTD1A site generator writes them as
  `MKTD1A.mktd1` (#8483). A lemma of a `.mktd1` file that is not an entry of the outline is named
  `lem_...`, like every library lemma (`mktd1/site/mktd1_outline.ML`). A later SML file cites a lemma of a `.mktd1` file with
  `Mktd1Reader.theorem NAME`, the citation that `DefGen.verify` returned, never a copy of its
  proof. The `.mktd1` files are in the fingerprint of the heap of `tools/heap_debug.sh`.
- A name in a justification is, in this order: a procedure of the table in `word`, a fact or
  hypothesis of the block, a theorem named in the pedestal (`Thm.named_theorems`, cited by
  `PThm_prf`), a library theorem that is an SML value and not named (`DefGen.cited`, filled by
  `DefGen.cite_as`), or a pedestal axiom with class parameters (`axiom`). A theorem
  or a fact takes arguments from left to right: `[t1, ..., tn]` instantiates it, a justification discharges its next premise,
  so `NAME [a, b] h k` is modus ponens twice. `use J ...` does the same when `J` is not a name. The bound variables
  are renamed only if a term would be captured.
  `unfold DEF [t1, ..., tn]` and `elem DEF [t1, ..., tn] [z]` name a pedestal definition;
  `compr [{y | phi}] [t]` gives `kappa_iff` for a literal comprehension; `choice [{x | phi}]` gives the instance
  `(exists x. x set /\ phi) --> (eps x. phi) in {x | phi}` of the axiom of global choice; `eqSub1` and `eqSub2` turn
  an equality into its two inclusions (`eq_sub1`, `eq_sub2`); `uniqueI {exists! y. phi} J1 J2` introduces
  `exists!` through the pedestal's binder definitions (`Thm.BinderDef`), from existence and
  `forall y w. phi /\ phi[w/y] --> y = w`; `uniqueE J` gives the two back, and `atMostI {! y. phi} J2`
  proves that there is at most one such y. A procedure
  is an SML function of the library that proves a schema; it is named, never expanded in the text.
  The procedures that take hypothetical proofs (`orE`, `cases`, `negI`, `classical`) take them as
  implications, proved by blocks.
- A variable may have a name like `\Gamma_1` or `A_{ij}` (`shared/libs/display_name.ML`, #8606). It is one word here and in
  the lexer; a malformed one is refused. The name in the syntax tree is the string of the file.
- `exI [t] J`, `orI1 J` and `orI2 J` take their formula from the formula to show; `exI {phi} [t] J`, `orI1 {B} J` and
  `orI2 {A} J` name it, which a `note` and a premise need. The formula to show is passed on through `andI J1 J2`, `bwd RULE J` and
  these three, so they, `botE` and `rewrite` may stand inside one another.
- Formulas are read by `mktd1/ansii_parser.ML` after two expansions: abbreviations
  (`abbrevFm`, `abbrevTerm`, replaced by their bodies in parentheses) and `forall x y.` into
  `forall x. forall y.`. The parser takes one variable per quantifier and `CIF ... FI` without
  parentheses around it.
- A refused step is reported with the file, the lemma, the step and its justification (PLAN 8, item 3).
  `use`, `fwd` and `bwd` show the rule and the formula it does not apply to: they usually differ in the name
  of a bound variable, which the pedestal compares as written, or in a definition that `unfold` has expanded
  (`Succ(B)` is `B u+ {B}` there).
- An abbreviation is applied to a class in parentheses: `(I)(a)`, since `I(a)` would give `I` a parameter.
- Budget (PLAN 12): a `.mktd1` file is not longer than the SML file it replaces; once that file is
  deleted, its size then (`DELETED_SML` in `tools/mktd1_source_sizes.py`). A shared file of
  general lemmas (`unordered_pair_members.mktd1`, decision `mktd1/shared-lemmas`) has no budget of
  its own.

## Conservative definitions and derived rules

- `definition NAME (x y) : LHS <--> RHS;` registers an object-level predicate definition
  (`PedestalDefinitions.new_pred_definition`); `definition NAME (x y) : LHS = RHS;` registers a class
  operator (`PedestalDefinitions.new_class_definition`); `definition NAME (x y) elem z : z in LHS <--> RHS;`
  registers a membership class definition (`PedestalDefinitions.new_membership_class_definition`);
  `defAlias ALIAS := NAME;` registers an alias (`PedestalDefinitions.register_alias`). Bound variables
  of the right-hand side are extracted automatically (`extraBoundFor`) and checked not to clash with
  parameters; new symbol heads (`TpSymbol`, `CpSymbol`) are declared in `AnsiiParser`, and already
  registered `PedestalDefinitions` heads are synced into `AnsiiParser` when the reader loads and before each file
  of the library chain is read.
- `discouraged NAME : REASON use A B allowed C D;` labels an entry whose use in new proofs is discouraged
  (`DiscouragedUsage.label`, `program/shared/libs/discouraged_usage.ML`; decision `systems/discouraged-usage`). It stands after the
  entry. `allowed` names the proofs that may cite it besides those of `use`; only `unchecked` and `demonstration` may do without `use`.
- `rule NAME [x y] (h1 : PHI1) ... : CONCLUSION proof ... qed;` defines a proof alias (`Thm.alias`,
  recorded in `SeqKitBase.alias_notes`), checked once at declaration time on placeholder hypotheses
  and cited in later justifications as `NAME [t1, t2] J1 ...` (shown as one `PAlias_prf` step).
  A parameter with arguments, `rule NAME [A B T(x)]`, stands for a term with the variable x; the instance is
  `NAME [A, B, x => {x}] J1 ...`. `injection` in `injections.mktd1` is such a rule.
  A class that is defined by its pairs (x, T(x)) needs no proof of its own that it is a map: `map_on`, `map_on_sets`, `map_on_pairs`,
  `map_on_pairs_with` (`class_function_graphs.mktd1`) and `map_in_arrow` (`function_spaces.mktd1`) give its domain and values.
  A new kind of syntax tree with at most two branches is an instance of `labelled_trees.mktd1`.
  An abbreviation before the rule may mention its parameters; it is read with those of each instance.

Test: `tests/test_mktd1_reader.py` (saves the MKTD1A heap with `tools/heap_debug.sh` if it is stale).
