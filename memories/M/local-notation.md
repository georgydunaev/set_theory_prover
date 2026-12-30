---
name: Local notation in theory files (.obt)
description: Section, let, Notation/open, where, calc, subscripts; how to convert a text to it
---
- Asked by Morty 2026-12-29 (fmul_cancel too large). Morty also wants ≠ and not /= everywhere, comments included; /= is still read. Coordinator's decision: convert the analysis, functional analysis and geometry texts too.
- Merged: PR 242 (the forms), 243 (texts/common), 245 (≠), 249 (texts/analysis), 251 (functional_analysis). PR 253 (differential_geometry): check that it is merged. Decision mktd3/local-notation; language: docs/reference/syntaxes/obt_file_syntax.tex, "Local notation".
- tools/theory_notation.py writes the forms out before the type checker reads a file; the type checker is unchanged. `python3 tools/theory_notation.py FILE.obt` prints the result.
- Signs, brought in by `open NAME ARG ;` in a Section: `group_signs G`, `groups_signs` (any group: x +_G y) in abelian_group.obt; `ring_signs R`; `field_signs K`, `scalar_signs K` (long names Ring, Scalar) in ordered_field.obt; `normed_signs K` (x +_E y, c *_E x, |x|_E, Vec E) in normed_space.obt; `complex_signs Z` (a *_Z b); `inner_signs E` (a *_C b, a *_R b, inner x y). (The sign c *_E x was replaced later: [scaling-and-symbol-links.md](scaling-and-symbol-links.md).)
- A subscript is the last parameter of its sign. If its name was declared before, the definition holds for this subscript only.
- Trap: these sets hide the numerals 0 and 1; write `zero` and `one` for the natural numbers, `Large` for (LargeType 0).
- Converter (scratch): /mnt/project-files/texts-tools/fold/. Copy it to /tmp/w; `REPO=<checkout> python3 /tmp/w/go3.py FILE...` converts files that are still in core form on origin/main, chooses the sections, and compares: "up to bound names: True" is the condition. Then `python3 tools/check_texts.py <folder>` (geometry takes about 4 minutes).
- New texts by the other project (#15, #18) may come in core form; convert them after they are merged.
- Not converted: model files, topology, numbers, continuum_hypothesis, schroedinger.
- Since PR 290 (2026-12-30): calc also takes <= and <, and proofs in named steps (proof take/assume/have/obtain/let/show qed); example texts/functional_analysis/baire.obt.
- Not done in the language: implicit arguments, Type and Const blocks inside a Section.
