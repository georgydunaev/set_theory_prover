# PLAN 11: the outline as the source (theory files)

Design note; the GitLab issues with label `theory-files` track its steps. Related:
`PLAN_8_LEMMA_INPUT.md` (input notation and proof steps for MKTD1). The choice between extending
`.nbg` and replacing it is the decision `mktd3/theory-files` in `docs/decided/decisions.txt`.

## The idea

Today the direction is SML -> outline: each entry is an SML record (`id`, `name`, `statement`
as an AST, `proofProgram` as an AST, in `program/mktd3/library/*.ML`), the list
`program/mktd3/library/verified_theorems.ML` collects them, `program/mktd3/outline.txt` places
them in sections, and `program/mktd3/site/MKTD3_html_generator.ML` prints the outline pages and the
site data file `MKTD3_outline.txt`.

Reverse it: a **theory file** that looks like the generated outline, with proofs, is the single
source of the theory. The SML kernel reads it, checks every entry in order, and the generators
print the pages from what was checked. The SML program becomes the prover (kernel, parser,
printer, tactics, generators); the mathematics lives in theory files.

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

## MKTD3 has one source format: the theory language replaces `.nbg`

MKTD3 already has a text front end, `.nbg` (`program/mktd3/nbg/nbg_surface_compiler.ML`, example
`program/mktd3/examples/verified_proofs_of.nbg`). Its grammar is the concrete syntax of
`NBGCompiler.Type` and `NBGCompiler.Expr` (`program/mktd3/nbg/nbg_compiler.ML`), an NBG-specific
AST: each defined predicate is its own type constructor (`TOrd`, `TPowerful`, `TFamily`, ...),
each axiom its own proof constructor (`EAxCompr`, `EAxPairing`, ...), and `NBGCompiler.typeCheck`
is a second, front-end type checker; `NBGKernelBridge` translates the result into
`DependentSyntax.Term`. The library records in `program/mktd3/library/*.ML` are
`DependentSyntax.Term` values built directly (universes, `Pi`, `Sigma`, `Id`, `Transport`,
W-types, lists, trees, declared constants `Const "..."`), which `.nbg` cannot write: a new
definition would need a new datatype constructor in the front end.

The theory language is therefore the concrete syntax of `DependentSyntax.Term` itself, with the
declared constants and their notation read from the kernel's declarations, and `.nbg` is
replaced, not kept beside it: its example theorems move into a theory file, and
`nbg_surface_compiler.ML` and `examples/verified_proofs_of.nbg` are deleted when MKTD3 switches
(step 4). Its lexer may be reused as code. The SML libraries written in the `NBGCompiler` AST
(`program/mktd3/nbg/nbg_*.ML`) are a further MKTD3 source format; they are exported through
`NBGKernelBridge` like the records (step 5).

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
5. A loader that checks a theory file block by block with the kernel and reports failures in
   words with the line number (PLAN 8, point 3).

## What to change

- `program/mktd3/outline.txt` and the name list in `verified_theorems.ML` disappear: order and
  sections come from the theory file.
- The record field `id` disappears (positions are generated, `docs/want/PRESENTATION_RULES.md`).
- The site data file `MKTD3_outline.txt` becomes the pretty-printed theory file.
- Statement comments in SML (`(* 56. ... *)`) disappear with the records.
- `.nbg` is deleted (section above).

## Open questions

- **MKTD1:** whether its theory files need an escape for entries that are genuinely programs, or
  whether PLAN 8's proof steps plus `Schema` blocks suffice. Not decided; answered before step 6.
- How a theory file names the kernel's declared postulates and axioms (generated, or a declared
  block checked against the kernel's table).

## Steps (each one block, one commit)

1. **Exporter, MKTD3.** Print every MKTD3 record as a theory-file block (statement and proof term
   in ASCII notation) as a generated file with a `--check`. No behaviour change. Generator
   `program/mktd3/theories/export_theory_file.ML`, run by `tools/mktd3_theory_export.sh`, output
   `build/MKTD3_THEORY_EXPORT.txt` (untracked; `--check` checks that every record prints).
2. **Grammar and reader, MKTD3.** Read the exported file back; check `parse . print = id` on all
   entries. Failures become tickets (principle 6).
3. **Schemas, MKTD3.** Replace the SML generator families of the MKTD3 library by `Schema`
   blocks; the exporter prints them as such.
4. **Switch MKTD3.** The kernel loads `program/mktd3/theories/*.obt`; delete the SML records, the
   name list, `program/mktd3/outline.txt`, `nbg_surface_compiler.ML` and
   `examples/verified_proofs_of.nbg` (its theorems moved into a theory file); the generators read
   the checked blocks.
5. **NBG libraries, MKTD3.** Export the `NBGCompiler`-AST libraries (`program/mktd3/nbg/nbg_*.ML`)
   through `NBGKernelBridge` into theory files and delete them, or ticket what does not translate.
6. **Proof steps for MKTD1** (PLAN 8, points 1 to 3), after the open MKTD1 question is answered.
7. **Switch MKTD1**, then NBGT and BASE, in the same way.
8. **Later:** a REPL/session reading theory files (PLAN 8, point 4); an encoding of theory files
   in MKTD3 for the self-metatheory.

## Checks of success

- One entry is edited in exactly one place.
- The kernel's verdicts and axiom footprints are identical before and after each switch
  (`tools/verify_kernels.sh`, `docs/generated/MKTD3_AXIOM_FOOTPRINT.txt`).
- No MKTD3 library entry in SML.
