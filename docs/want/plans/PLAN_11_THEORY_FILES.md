# PLAN 11: the outline as the source (theory files)

Design note; the GitLab issues with label `theory-files` track its steps. Related:
`PLAN_8_LEMMA_INPUT.md` (input notation and proof steps for MKTD1A). Decisions:
`mktd3/nbg-and-obt` and `mktd3/two-stages` in `docs/decided/decisions.txt`.

## The idea

Two stages (decision `mktd3/two-stages`). A text file is the single source of the
theory: for MKTD3 a `.mktd3` file. Stage 1, the pedestal, checks it against the MKTD3 pedestal and writes a
**theory file** (`.obt`). Stage 2, the type checker and printer, checks the `.obt` file by its own rules
and prints the pages from what was checked. Theories without a pedestal (ZFCT, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE, Metamath) are written
in `.obt` directly and use stage 2 alone. The SML program becomes the prover (pedestal, parser,
printer, tactics, generators); the mathematics lives in text files.

This is the Isabelle architecture: Isabelle is itself a generic LCF-style prover. Its
pedestal (Pure, a logical framework) is written in ML; object logics (HOL, ZF, FOL) and their
libraries are written in `.thy` theory files (language Isar). Obelisk would do the same with the
SML pedestals as Pure and MKTD1A/MKTD3 as object theories.

## Name and place

- The file: **theory file**, extension `.obt` (Obelisk theory). The sources of the MKTD3 library are the
  `.mktd3` files in `program/mktd3/theories/`, e.g. `program/mktd3/theories/class_algebra.mktd3`,
  inside the layout checked by `tests/test_program_layout.py`; a later system gets
  `program/<system>/theories/`.
- The language: **Obelisk theory language**. Not "ODL" (taken by the bootstrap's machine) and not
  "Isar" (Isabelle's).
- The outline page stays the outline: it is the theory file printed in the site notation.

## The theory language and `.mktd3`

MKTD3 already has a text format, `.mktd3` (`program/mktd3/surface/proof_expression_reader.ML`). Both formats are
kept (decision `mktd3/nbg-and-obt`): `.mktd3` is checked against a pedestal, and `.obt` files may be generated
from it.

A `.obt` file is independent of every pedestal. It declares its types by their rules, and its theorems are
checked by these rules (`program/obt/obt_type_checker.ML`, example `program/obt/std/`). `./obelisk obt` writes a `.mktd3` file in
this form, with the rules from `program/mktd3/theories/mktd3_types.obt` that it uses. The MKTD3 export of
step 2 is still the concrete syntax of `DependentSyntax.Term`, without declarations of types.
`tools/mktd3_library_to_obt.py` writes the library records, and with `--nbg` the proofs of `program/mktd3/library/nbg_*.ML`,
as `.obt` files and reports what their own rules prove.

## Why it is a good idea

1. **Define once (principle 2) is better met.** Today one entry is written in up to five places:
   the record, its comment that repeats the statement in words (`(* 56. Binary Union: z in ... *)`),
   the name list in `verified_theorems.ML`, the section in `outline.txt`, the notation in
   `program/mktd3/site/mktd3_symbol_references.ML`. A theory file holds the declaration, notation,
   statement, proof and position in one block.
2. **Readable sources.** `(z ∈ (A ∪ B)) ↔ (z ∈ A ∨ z ∈ B)` instead of
   `Iff (In (Var "z") (App (App (Const "BinUnion", Var "A"), Var "B"))) (...)`. Mathematicians
   can review and write entries without knowing the SML AST (aim A, goal 8 of `GOALS.txt`).
3. **The self-metatheory aim.** A theory as a text in a defined grammar is the natural object to
   encode, quote and reason about inside MKTD3; the bootstrap's self-hosting plan could later read
   the same files.
4. **LCF soundness is unchanged.** The parser is untrusted: it only produces ASTs, which the
   pedestal checks exactly as now. A wrong parse can only state a different theorem, which the
   round-trip check and the printed outline show.

## Costs and risks

- **Proofs written by SML programs.** Many MKTD1A proofs are forward-style SML using the kit
  (`program/mktd1/library/seq_kit_base.ML`), and some entries are produced by generator functions
  (`program/mktd1/library/def_generators.ML`, local `let` helpers). MKTD1A needs a proof-step
  language (PLAN 8) before it can move.
- **MKTD3 is the easy case.** Its proofs are already lambda terms (`proofProgram`), so a proof is
  a term in the file: `Thm name : stmt := term`. MKTD3 is the pilot. Entries whose proof term is
  computed by a search (`classEquation`, `routine` in `library_class_algebra.ML`) are exported as
  the term the search returned.
- **Notation must be unambiguous and round-trip:** `parse (print e) = e` for every entry,
  checked by a generator over the whole library. Where one glyph serves two roles (today's
  outline prints the conjunction of `def_binary_inter` as `×`), the input side must still tell
  them apart.
- **Portability.** Parser in plain SML, no Poly/ML-only features (CakeML, AGENTS.md section 3,
  principle 7).

## Open questions

- How a theory file names the pedestal's declared postulates and axioms (generated, or a declared
  block checked against the pedestal's table).

## Steps (each one block, one commit)

Steps 1 to 4 are done (#8419 to #8422): the MKTD3 library is written in `.mktd3` files, checked by the
pedestal and turned into `.obt` files. The grammar of `.obt` is in `program/obt/obt_type_checker.ML.dev.md`, the
term layer of `.mktd3` in `program/mktd3/theories/pedestal_term_reader.ML.dev.md`.

4a. **One printer of pages.** The MKTD3 pages are printed from the generated `.obt` files by
   `program/obt/site/` after `obt_type_checker` (stage 2); a `.obt` file from stage 1 says which system
   checked each entry and which axioms its proof uses. Done (`program/obt/site/mktd3_pages.ML`).
5. **NBG libraries, MKTD3.** Written: `program/mktd3/library/nbg_basic.mktd3` to `nbg_ordinals.mktd3` state the
   189 theorems of the SML proofs under the same names, and the MKTD3 pedestal accepts each proof
   (`tests/test_nbg_theory_files.py`). Deleting the SML files needs the operator's approval. What stays in SML:
   - `nbg_quat_ext.ML` and `nbg_quat_stage3.ML`: they are programs that compute with quoted formulas (schemas of
     reflection, stratification), and hold no written-out proof.
   - `mkMapApply`, `isTransfiniteRecSolution` and `mkTransfiniteRecGraph` (`nbg_function_spaces.ML`, `nbg_ordinals.ML`):
     definitions that no theorem uses; the first needs the description operator, for which MKTD3 has no rule.
6. **MKTD1A:** its library as source text is `archive/PLAN_12_MKTD1A_SOURCE.md`.
7. **NBGT and BASE.** Written, each in a proof language of its own (the systems share no code):
   - NBGT: `program/nbgt/theorems.nbgt`, all 8 theorems, read by `nbgt_reader.ML`. The Hilbert proofs are the same as
     those of `nbgt_theorems.ML`, step by step (`tests/test_nbgt_reader.py`).
   - BASE: `program/base/theories/*.base`, the theorems of `base_theorems.ML`, `base_pairs.ML`, `base_sets.ML` and
     `base_relations.ML` with the same names and statements, read by `base_reader.ML` (`tests/test_base_reader.py`).
   - Left: the pages, the Rocq and `.obt` checks and MKTDS still load the SML theorems. When they load the text, the
     SML proofs can go; that needs the operator's approval.
   - What stays in SML: the readers, the derived rules and the proof search (`*_deduction.ML`, `base_trees.ML`,
     `base_prover.ML`, `class_prover.ML`, `base_library.ML`, the first part of `nbgt_theorems.ML`), which are programs; the
     theorem `BaseTheorems.comprehension`, on which the search is built; and `base_inference.ML`, whose theorems
     are computed from two tables of clauses (formulas and derivability): one function makes the closure
     theorem of each clause, another the induction over all of them.
8. **Later:** a REPL/session reading theory files (PLAN 8, point 4); an encoding of theory files
   in MKTD3 for the self-metatheory.

## Checks of success

- One entry is edited in exactly one place.
- The pedestal's verdicts and axiom footprints are identical before and after each switch
  (`tools/verify_pedestals.sh`, `docs/generated/MKTD3_AXIOM_FOOTPRINT.txt`).
- No MKTD3 library entry in SML.
