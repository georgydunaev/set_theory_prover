# PLAN 11: the outline as the source (theory files)

Design note, nothing built yet. Written 2026-12-16 for the operator's review. Related:
`PLAN_8_LEMMA_INPUT.md` (input notation and proof steps for MKTD1), the `.nbg` front end of
MKTD3 (`program/mktd3/nbg/`, `examples/verified_proofs_of.nbg`).

## The idea

Today the direction is SML -> outline: each entry is an SML record (`id`, `name`, `statement`
as an AST, `proofProgram` as an AST, in `program/mktd3/library/*.ML`), the list
`verified_theorems.ML` collects them, `program/mktd3/outline.txt` orders them by name, and the
generator prints `generated/MKTD3_outline.txt`.

Reverse it: a **theory file** that looks like the generated outline, with proofs, is the single
source of the theory. The SML kernel reads it, checks every entry in order, and the generators
print the pages from what was checked. The SML program becomes the prover (kernel, parser,
printer, tactics, generators); the mathematics lives in theory files.

This is the Isabelle architecture: Isabelle is itself a generic LCF-style prover. Its
kernel (Pure, a logical framework) is written in ML; object logics (HOL, ZF, FOL) and their
libraries are written in `.thy` theory files (language Isar), which may embed ML where a
program is needed. Obelisk would do the same with the SML kernels as Pure and MKTD1/MKTD3 as
object theories.

## Name

- The file: **theory file**, extension `.obt` (Obelisk theory), one per system and subject, e.g.
  `theories/mktd3/class_algebra.obt`.
- The language: **Obelisk theory language**. Not "ODL" (taken by the bootstrap's machine) and not
  "Isar" (Isabelle's).
- The outline page stays the outline: it is now the theory file printed in the site notation.

## Why it is a good idea

1. **Define once (principle 2) is better met.** Today one entry is written in up to five places:
   the record, its comment that repeats the statement in words (`(* 56. Binary Union: z in ... *)`),
   the name list in `verified_theorems.ML`, the order in `outline.txt`, the notation in
   `mktd3_symbol_references.ML`. A theory file holds the declaration, notation, statement, proof
   and position in one block.
2. **Readable sources.** `(z ∈ (A ∪ B)) ↔ (z ∈ A ∨ z ∈ B)` instead of
   `Iff (In (Var "z") (App (App (Const "BinUnion", Var "A"), Var "B"))) (...)`. Mathematicians
   can review and write entries without knowing the SML AST (aim A, goal 6 of `GOALS.txt`).
3. **The self-metatheory aim.** A theory as a text in a defined grammar is the natural object to
   encode, quote and reason about inside MKTD3; the bootstrap's self-hosting plan could later read
   the same files.
4. **LCF soundness is unchanged.** The parser is untrusted: it only produces ASTs, which the
   kernel checks exactly as now. A wrong parse can only state a different theorem, which the echo
   (below) shows.

## Costs and risks (stated plainly)

- **Proofs written by SML programs.** Many MKTD1 proofs are forward-style SML using the kit
  (`seq_kit_base.ML`), and some entries are produced by generator functions (`def_generators.ML`,
  local `let` helpers). A theory file needs either a proof-step language (PLAN 8) or an embedded
  `ML` block, as Isabelle has. Without one of them, MKTD1 cannot move.
- **MKTD3 is the easy case.** Its proofs are already lambda terms (`proofProgram`), so a proof is
  just a term in the file: `Thm name : stmt := term`. MKTD3 should be the pilot.
- **Notation must be unambiguous and round-trip:** `parse (print e) = e` for every entry,
  checked by a generator over the whole library. Where one glyph serves two roles (today's
  outline prints the conjunction of `def_binary_inter` as `×`), the input side must still tell
  them apart.
- **Order of work.** The per-system reorganisation (#8268) and the rule simplification (#8269)
  come first; moving the library into text before the rules settle would mean translating twice.
- **Portability.** Parser in plain SML, no Poly/ML-only features (CakeML, section 7 of AGENTS.md).

## What to add

1. A grammar `docs/reference/theory_language.md` (one file), generated keywords from
   `libs/notation.ML` so that a symbol change is still one change in one file.
2. A parser `program/shared/theory_reader.ML`: text -> list of blocks
   (`Typ`, `Symb` with `Notation`, `Axm`, `Def`, `Thm`/`Lem` with proof, `= Section`,
   `{Structure}`, `#` comments). It reuses the existing formula readers where possible
   (`mktd1/ansii_parser.ML` for MKTD1, the `.nbg` front end for MKTD3).
3. An exporter `tools/export_theory_file` (SML) that prints today's records as a theory file,
   so the translation is mechanical and the round-trip check is possible.
4. A loader that checks a theory file block by block with the kernel and reports failures in
   words with the line number (PLAN 8, point 3).
5. A `ML ‹...›` escape block for entries that are genuinely programs (generator families),
   kept small and listed.

## What to change

- `outline.txt` and the name list in `verified_theorems.ML` disappear: order and sections come
  from the theory file.
- The record field `id` disappears (positions are generated, PRESENTATION_RULES).
- `generated/MKTD3_outline.txt` stops being a separate artefact or becomes the pretty-printed
  theory file.
- Statement comments in SML (`(* 56. ... *)`) disappear with the records.

## Steps (each one block, one commit)

1. **Exporter, MKTD3.** Print every MKTD3 record as a theory-file block (statement and proof term
   in ASCII notation). No behaviour change; output under `generated/`, not committed by hand.
2. **Grammar and parser, MKTD3.** Read the exported file back; check `parse . print = id` on all
   entries. Failures become tickets (principle 6).
3. **Switch MKTD3.** The kernel loads `theories/mktd3/*.obt`; delete the SML records, the name
   list and `mktd3/outline.txt`; the generators read the checked blocks. Note the removals in
   `docs/REMOVED_DOCUMENTS.md`.
4. **Proof steps for MKTD1** (PLAN 8, points 1 to 3) plus the `ML` escape block.
5. **Switch MKTD1**, then NBGT and BASE, in the same way.
6. **Later:** a REPL/session reading theory files (PLAN 8, point 4); an encoding of theory files
   in MKTD3 for the self-metatheory.

## Checks of success

- One entry is edited in exactly one place.
- The kernel's verdicts and axiom footprints are identical before and after each switch
  (`tools/verify_kernels.sh`, `MKTD3_AXIOM_FOOTPRINT.txt`).
- No library entry in SML except those in listed `ML` blocks.
