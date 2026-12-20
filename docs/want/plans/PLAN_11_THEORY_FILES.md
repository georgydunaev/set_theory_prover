# PLAN 11: the outline as the source (theory files)

Design note; the GitLab issues with label `theory-files` track its steps. Related:
`PLAN_8_LEMMA_INPUT.md` (input notation and proof steps for MKTD1). Decisions: `mktd3/theory-files`,
`mktd3/nbg-and-obt` and `mktd3/two-stages` in `docs/decided/decisions.txt`.

## The idea

Before step 4 the direction was SML -> outline: each entry is an SML record (`id`, `name`, `statement`
as an AST, `proofProgram` as an AST, in `program/mktd3/library/*.ML`), the list
`program/mktd3/library/verified_theorems.ML` collects them, `program/mktd3/outline.txt` places
them in sections, and `program/mktd3/site/MKTD3_html_generator.ML` prints the outline pages and the
site data file `MKTD3.obt`.

Reverse it, in two stages (decision `mktd3/two-stages`). A text file is the single source of the
theory: for MKTD3 a `.mktd3` file. Stage 1, the kernel, checks it against the MKTD3 kernel and writes a
**theory file** (`.obt`). Stage 2, the checker and printer, checks the `.obt` file by its own rules
and prints the pages from what was checked. Theories without a kernel (ZFCT, ROCQ, LEAN, HoTT, AnTT) are written
in `.obt` directly and use stage 2 alone. The SML program becomes the prover (kernel, parser,
printer, tactics, generators); the mathematics lives in text files.

This is the Isabelle architecture: Isabelle is itself a generic LCF-style prover. Its
kernel (Pure, a logical framework) is written in ML; object logics (HOL, ZF, FOL) and their
libraries are written in `.thy` theory files (language Isar). Obelisk would do the same with the
SML kernels as Pure and MKTD1/MKTD3 as object theories.

## Name and place

- The file: **theory file**, extension `.obt` (Obelisk theory), one per system and subject. MKTD3
  theory files live in `program/mktd3/theories/`, e.g. `program/mktd3/theories/class_algebra.obt`,
  inside the layout checked by `tests/test_program_layout.py`; a later system gets
  `program/<system>/theories/`.
- The language: **Obelisk theory language**. Not "ODL" (taken by the bootstrap's machine) and not
  "Isar" (Isabelle's).
- The outline page stays the outline: it is the theory file printed in the site notation.

## The theory language and `.mktd3`

MKTD3 already has a text format, `.mktd3` (`program/mktd3/nbg/nbg_surface_compiler.ML`). Both formats are
kept (decision `mktd3/nbg-and-obt`): `.mktd3` is checked against a kernel, and `.obt` files may be generated
from it.

A `.obt` file is independent of every kernel. It declares its types by their rules, and its theorems are
checked by these rules (`program/obt/obt_checker.ML`, example `program/obt/types.obt`). `./obelisk obt` writes a `.mktd3` file in
this form, with the rules from `program/mktd3/theories/mktd3_types.obt` that it uses. The MKTD3 export of
step 2 is still the concrete syntax of `DependentSyntax.Term`, without declarations of types.
`tools/mktd3_library_to_obt.py` writes the library records, and with `--nbg` the proofs of `program/mktd3/nbg/`,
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
   kernel checks exactly as now. A wrong parse can only state a different theorem, which the
   round-trip check and the printed outline show.

## Costs and risks

- **Proofs written by SML programs.** Many MKTD1 proofs are forward-style SML using the kit
  (`program/mktd1/library/seq_kit_base.ML`), and some entries are produced by generator functions
  (`program/mktd1/library/def_generators.ML`, local `let` helpers). MKTD1 needs a proof-step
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

## What to add

1. A grammar `docs/reference/theory_language.md` (one file), with the keywords and glyphs
   generated from `program/shared/libs/notation.ML` and `program/shared/libs/unicodedefs.ML`, so
   that a symbol change is still one change in one file.
2. A reader for MKTD3, `program/mktd3/theories/theory_reader.ML`: text -> list of blocks
   (`Typ`, `Con` with notation, `Axm`, `Def`, `Thm`/`Lem` with proof term, `Schema`, `= Section`,
   `{Structure}`, `#` comments), producing `DependentSyntax.Term` values. Its term reader starts
   from `DependentParser` (`program/mktd3/odl/dependent_parser.ML`), which already reads
   `DependentSyntax` terms, so that MKTD3 keeps one reader of terms.
3. **Schemas as a declared construct.** A family of entries made today by an SML generator
   function (in the style of `def_generators.ML`) is one `Schema` block: a name, typed parameters,
   and the statement and proof term over them, plus the list of instances. The loader instantiates
   it; entries stay data. MKTD3 theory files have no ML escape block.
4. An exporter (SML generator under `program/mktd3/`) that prints today's records as theory-file
   text, so the translation is mechanical and the round-trip check is possible.
5. A loader that checks a file block by block (stage 1 with the kernel, stage 2 with `obt_checker`) and reports failures in
   words with the line number (PLAN 8, point 3).

## What to change

- `program/mktd3/outline.txt` and the name list in `verified_theorems.ML` disappear: order and
  sections come from the theory file.
- The record field `id` disappears (positions are generated, `docs/want/PRESENTATION_RULES.md`).
- The site data file `MKTD3.obt` becomes the theory file written by stage 1.
- Statement comments in SML (`(* 56. ... *)`) disappear with the records.

## Open questions

- **MKTD1:** whether its theory files need an escape for entries that are genuinely programs, or
  whether PLAN 8's proof steps plus `Schema` blocks suffice. Not decided; answered before step 6.
- How a theory file names the kernel's declared postulates and axioms (generated, or a declared
  block checked against the kernel's table).

## Step 4: the extension of `.mktd3` (proposal, for the operator's review)

The MKTD3 library records are `DependentSyntax.Term` values; `.mktd3` reads only the `NBGCompiler` AST
(classes, formulas, proofs of class theory), which has no universes, `Pi`/`Sigma` over types, `Id`,
`transport`, W-types, lists, trees, `Nat` or declared constants. The proposal:

1. **A term layer.** A `.mktd3` file of theory MKTD3 may contain declarations whose statement and
   proof are written in the concrete syntax of `DependentSyntax.Term`, read by
   `program/mktd3/theories/theory_reader.ML` (its round trip is checked on every record, step 2).
   They bypass `NBGCompiler` and `NBGKernelBridge` and go to the MKTD3 kernel directly. Reason: MKTD3
   keeps one reader of terms, and no second AST is built for constructs the kernel already has. The
   class layer stays for NBGT, BASE and ZFCT files, and a term-layer theorem may cite a class-layer
   theorem of the same file, since both reach the kernel as terms.
2. **Readable binders in the term layer.** `Pi (A B : Class) -> T`, `fn (A B : Class) => e` and
   `(f a b)` as abbreviations, expanded before the kernel, as `.mktd3` already does for `forall`/`Lam`;
   the reader's printed form stays accepted.
3. **Proofs by search: `by TACTIC N`.** 2 of the library files (`library_base.ML`,
   `library_class_algebra.ML`) prove by search (`routine`, `classEquation`). The search is not
   trusted: it runs in stage 1, the kernel checks the term it returns, and the `.obt` file written by
   stage 1 holds that whole term. Without `by`, the source would hold the expanded terms, the
   largest over 100 KB on one line (`build/MKTD3_THEORY_EXPORT.txt`).
4. **Constants.** `constant NAME : T;` for each entry of the constant table in `library_base.ML`.
5. **Order and sections.** `section NAME;` and `subsection NAME;` lines in the `.mktd3` files replace
   `program/mktd3/outline.txt`; one `.mktd3` file per present library file, in
   `program/mktd3/theories/`, and one file of `use` lines gives the order of the whole library.
6. **No record numbers.** The field `id` goes; positions are generated.

Example: the beginning of `library_class_algebra.ML` in this form.

```
theory MKTD3;
use "definitions.mktd3";

section "The algebra of classes";
subsection "The lattice of classes";
term theorem thm_inter_comm : Pi (A B : Class) -> (Id Class (BinInter A B) (BinInter B A))
  by classEquation 3;
term theorem thm_inter_idem : Pi (A : Class) -> (Id Class (BinInter A A) A)
  by classEquation 3;
subsection "The order by inclusion";
term theorem thm_subset_inter :
  Pi (A B C : Class) -> (Iff (Subset C (BinInter A B)) (And (Subset C A) (Subset C B)))
  by routine 3;
```

Open questions before the compiler is changed:

- How the definitions of constants are written (a `constant NAME : T := body;` form, or the
  defining axioms as now), after checking how the kernel unfolds them.
- Whether the term layer uses the keyword `term theorem`, or `theorem` with the layer detected
  from the statement.
- Which records the SML helper functions build in a way that no `.mktd3` form can state yet; each
  becomes a ticket and stays in SML until then (#8422).

## Steps (each one block, one commit)

1. **Exporter, MKTD3.** Print every MKTD3 record as a theory-file block (statement and proof term
   in ASCII notation) as a generated file with a `--check`. No behaviour change. Generator
   `program/mktd3/theories/export_theory_file.ML`, run by `tools/mktd3_theory_export.sh`, output
   `build/MKTD3_THEORY_EXPORT.txt` (untracked; `--check` checks that every record prints).
2. **Grammar and reader, MKTD3.** Read the exported file back; check `parse . print = id` on all
   entries. Failures become tickets (principle 6).
3. **Schemas, MKTD3.** Theory files have `Schema` blocks. The exporter writes the theorems of the SML
   helper functions in full (decision mktd3/schema-export).
4. **Switch MKTD3.** The library is written in `.mktd3` files, which the kernel checks and turns into
   `.obt` files (stage 1); `.mktd3` is extended where the records use constructs it cannot write. Delete
   the SML records, the name list and `program/mktd3/outline.txt`, after the operator approved the
   deletions.
4a. **One printer of pages.** The MKTD3 pages are printed from the generated `.obt` files by
   `program/obt/site/` after `obt_checker` (stage 2); a `.obt` file from stage 1 says which system
   checked each entry and which axioms its proof uses; `MKTD3_html_generator.ML` goes.
5. **NBG libraries, MKTD3.** Export the `NBGCompiler`-AST libraries (`program/mktd3/nbg/nbg_*.ML`)
   through `NBGKernelBridge` into theory files, or ticket what does not translate. Deleting the SML
   files needs the operator's approval.
6. **Proof steps for MKTD1** (PLAN 8, points 1 to 3), after the open MKTD1 question is answered.
7. **Switch MKTD1**, then NBGT and BASE, in the same way.
8. **Later:** a REPL/session reading theory files (PLAN 8, point 4); an encoding of theory files
   in MKTD3 for the self-metatheory.

## Checks of success

- One entry is edited in exactly one place.
- The kernel's verdicts and axiom footprints are identical before and after each switch
  (`tools/verify_kernels.sh`, `docs/generated/MKTD3_AXIOM_FOOTPRINT.txt`).
- No MKTD3 library entry in SML.
