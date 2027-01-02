# program/base/base_reader.ML: theories of BASE as text

`theories/*.base` hold the definitions and theorems of BASE as text: `basic.base`, `pairs.base`, `sets.base`,
`existence.base`, `products.base`, `relations.base`, `functions.base`, `numbers.base`, each using one before it. The reader builds each proof with `BaseTrees` and with the two proof
searches, so every theorem is a value of `BasePedestal.thm`. It is not trusted: a wrong reader can refuse a proof, or prove another
formula than the text says, but no formula that is not derivable.

Two steps: `base_syntax.ML` parses a whole file, with its proofs, and proves nothing; `base_reader.ML` then carries out the declarations one after
the other. So a mistake in the syntax is reported before any theorem of the file is proved. [WHY] The first step can be translated to a theory file
(`docs/want/SELF_HOSTING_PLAN.md`, item 8), the proof searches of the second cannot.

The language: `docs/reference/syntaxes/base_file_syntax.tex`; its grammar: `docs/reference/syntaxes/grammars/base.peg`. [WHY] The language is BASE's own; NBGT has another one
(`../nbgt/nbgt_reader.ML.dev.md`), because each system has its own proof language (operator, 2026-12-30).

A definition is notation: the reader gives the expanded formula to the pedestal. A refusal names the file and the line on which the refused declaration or line of a proof begins.

A comment directly above a declaration is shown in the outline, before the statement; one with an empty line below it is a heading of the file and is
not shown. The sections of the outline are the files, with the titles of `base_files.ML`. `lemma` is for a step that no reader looks for.

`unfolding` names only the predicates that the search needs (measured 2027-01-02: with fewer names it is as fast as with all).

Test: `tests/test_base_reader.py`.
