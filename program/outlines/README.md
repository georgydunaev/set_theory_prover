# Outline sections

`mktd1_sections.txt` and `mktd2_sections.txt` define the sections of the generated outlines
(`generated/outline_mktd1.html`, `outline_mktd2.html`). They are read by
`html_common.ML` (`read_outline_spec`, `outline_tree`); the generators supply the rows.

```
# comment
= Section title [open]        one "=" per level; [open] = expanded on the page,
== Subsection                 otherwise collapsed
entry_name                    places an entry (it keeps its number)
  lem_name                    indented: a lemma proved for the entry above
```

Rules (checked by the generator):
- every name must exist, and an entry is placed at most once;
- an entry that is not placed appears in the collapsed section "Not yet sorted";
- MKTD1: every axiom is placed under the top-level section `Axioms`;
- MKTD1 lemmas: `lem_X_membership` belongs to `def_X` without being listed; congruence
  lemmas (built only when a proof needs them) form the collapsed section "Congruence rules";
  other unlisted lemmas go to the collapsed section "Other lemmas".

Expand the sections a reader comes for (axioms, functions, ordinals, cardinals, ...); collapse
supporting material.
