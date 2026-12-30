---
name: Comments and examples of definitions in the libraries
description: How each definition of a library outline is explained; read before adding one
---
- Asked by Morty 2026-12-30: each definition of the functional analysis outline has a comment that says what its arguments are, an example, and sometimes a counterexample. Done for all 627 (PR 277, 278). The coordinator read "all definitions" as this outline only; Analysis and Differential geometry are not done.
- Rule: decision mktd3/definition-comments in set_theory_prover. Lines beginning "# Example: " and "# Counterexample: " above the block are shown after the statement in the outline (tools/library_outlines.py). New definitions in texts/functional_analysis need them too.
- Examples are prose, checked by nobody. Morty asked about `el`: it is the set of elements of an abelian group (Analysis outline).
- Helper that puts comments above definitions from a list "Name | meaning | example | counterexample": /mnt/project-files/texts-tools/definition-comments/ins.py. Run it once per file; twice doubles the comments.
