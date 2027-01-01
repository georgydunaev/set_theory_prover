# program/mktds/mktds_reader.ML: the source format .mktds

Which texts belong to the format and what they mean: `docs/reference/syntaxes/mktds_file_syntax.tex`. The files in this format are
libraries (`docs/reference/LIBRARIES.md`); `library.mktds` belongs to the system itself. Tests: `tests/mktds_pedestal.ML` (accepted and refused texts), `tests/test_mktds_theory_files.py` (libraries and
definitions), `tests/test_file_syntaxes.py` (the grammar).

- `[WHY]` `mktds_syntax.ML` reads names, formulas, definitions and statements, and proves nothing; this file reads the proofs, and needs the search of `by` for that. So the first
  file can be translated into a theory file (`tools/sml_to_obt.py`; `test_statements_of_mktds` in `tests/test_sml_to_obt.py` compares the two), without the searches, which the translator refuses.
- `[WHY]` There are two ways to write a proof, and they can be mixed. A step `n = rule ...;` is one use of a rule: the file then shows what the pedestal checks. Until 31 December 2026 it was the only way, and
  the induction on elements took 70 such steps. A proof in blocks (`fix`, `assume`, `have`, `obtain`, `show`, ...) says what is proved and from what, and `by` finds the uses of the rules (`mktds_reasons.ML`); the
  same proof has 15 lines. The words are those of mathematical texts. The language is MKTDS's own: the readers of the other systems are not joined with it.
- `[WHY]` `have`, `obtain`, `suppose` and `calc` state their formula, so a reader need not compute it. Only `assume` may leave it out, because it stands in the statement.
- `[WHY]` The reader reads a block from the goal: each word changes what is left to prove, and gives a function that turns a proof of the new goal into one of the old goal.
- `[WHY]` The conditions behind `if` hold from the first step on. Each step that begins a proof (`assume`, `definition`, `axiom`, `theorem`)
  gets them, so the pedestal evaluates every formula under them. The result may need fewer: then the scheme is weaker than it could be, and
  the reader does not notice.
- `[WHY]` A capital letter marks a metavariable for a term or formula, as the pages show them. The sort is known from the place in the text.
- `[WHY]` A proof is read into `MKTDSSchemes.proof` and not only into a theorem, so that a later scheme can use it with metavariables.
- What a proof cites is recorded for the file only (`MKTDSTheorems.citations`); the labels `discouraged` are checked against it.
- A theorem with a proof in Standard ML can be cited, if a library that the file uses has given it (`MKTDSTheoryFiles.give`).
- `[WHY]` A file sees only the names of the libraries that it uses. The pedestal and the tables of `mktds_theory_files.ML` know all that happens to be loaded, so without this rule a file could pass
  or fail by the order of loading. `Libraries.give` records which library gives a name; the definitions of Standard ML get there through `define_symbol` in `mktds_proof_codes.ML`.
  `tools/libraries.py` finds most missing `use` lines before Poly/ML starts.
- `[WHY]` A step may not have the name of a symbol that the file does not see, because the reader decides by the name what a word is.
- `[WHY]` The reader adds all conditions stated to a scheme, also those that the proof does not need. The theorem then depends on the statement alone, so a new proof cannot disturb a user.
- `[WHY]` A definition has its arguments and meaning in the form of a scheme, not `:=`: the body may be a formula or a term, and what follows `:` is what the declaration says. Its refusals repeat conditions of the
  pedestal only to say which name is wrong; `MKTDSPedestal.define` decides.
