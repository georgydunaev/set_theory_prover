# program/mktds/mktds_reader.ML: the source format .mktds

Which texts belong to the format and what they mean: `docs/reference/syntaxes/mktds_file_syntax.tex`. The library in this format is
`library.mktds`; `mktds_system_theorems.ML` reads it. Test: `tests/mktds_pedestal.ML` (accepted and refused texts), `tests/test_file_syntaxes.py` (the grammar).

- `[WHY]` A proof is a list of named steps, one for each use of a rule, and nothing is searched. So the file shows what the pedestal checks,
  and the reader has no logic of its own: a wrong step is refused by the rule.
- `[WHY]` The conditions behind `if` hold from the first step on. Each step that begins a proof (`assume`, `definition`, `axiom`, `theorem`)
  gets them, so the pedestal evaluates every formula under them. The result may need fewer: then the scheme is weaker than it could be, and
  the reader does not notice.
- `[WHY]` A capital letter marks a metavariable for a term or formula, as the pages show them. The sort is known from the place in the text.
- `[WHY]` A proof is read into `MKTDSSchemes.proof` and not only into a theorem, so that a later scheme can use it with metavariables.
- What a proof cites is recorded for the file only (`MKTDSTheorems.citations`); the labels `discouraged` are checked against it.
- A theorem with a proof in Standard ML can be cited (`library`), if `mktds_system_theorems.ML` proves it before it reads the file.
