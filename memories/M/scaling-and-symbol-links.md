---
name: Scaling sign and links to defining axioms
description: How \Scaling and the links from symbols to defining axioms work; read before changing either
---
- Asked by Morty 2026-12-30; Morty chose "Build it, with a central dot" the same day.
- Scaling (PR 282, merged): write `c x` (space) or `c \Scaling_E x` in .obt; pages show c ⋅ x. The space is a scaling only where the declared types show it (tools/theory_notation.py). It replaces the former `c *_E x`. Decision mktd3/scaling. Converter for new texts: /mnt/project-files/texts-tools/scaling/.
- Defining axioms (PR 285): decision systems/defining-axioms. MKTD1A and MKTD3 outlines: computed by program/shared/html/defining_axioms.ML, corrected by hand in docs/reference/defining_axioms.txt; a new axiom without a symbol stops the render. Libraries: a line `# Defining SYMBOL: LAW, LAW` in the .obt file.
- 2026-12-30, Morty approved the MKTD1A and MKTD3 lists of axioms that define no symbol, and asked for them as files and for the other systems too. All systems with axioms are done; lists in docs/reference/non_defining_axioms/ (written by tools/non_defining_axioms.py from defining_axioms.txt). Morty checks the new lists for anything forgotten.
- Morty's reason: common symbols (el, isSet) must not collect many links.
