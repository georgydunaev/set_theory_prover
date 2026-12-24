# Outline sections

`program/mktd1/outline.txt` defines the sections of the generated MKTD1 outline
(`MKTD1/MKTD1_outline.html`; short name `MKTD1/outline.html`), read by `html_common.ML` (`read_outline_spec`,
`outline_tree`). The MKTD2 and MKTD3 outlines take their sections from the `section` and `subsection` lines of
`program/mktd3/theories/library.mktd3` and the files it uses (`read_nbg_outline_spec`), in the order of checking.
The generators supply the rows.

```
# comment
= Section title               one "=" per level; expanded on the page
== Subsection [closed]        [closed]: collapsed on the page
== Pairs {Pairs}              {Name}: the section is a structure (see below)
entry_name                    places an entry or a constant
  lem_name                    indented: a lemma proved for the entry above
```

Layout:
- everything is expanded by default except the lemma groups, which are not needed on their own:
  "Lemmas proved for it" under a theorem, "Congruence rules", "Other lemmas";
- the outline of every system starts with its rules: the rule blocks of the theory file (MKTD2, MKTD3, ZFCT,
  ROCQ, LEAN, HoTT, AnTT), the records "Inference rules" of the generator (NBGT, BASE), or the rows of
  `docs/reference/proof_constructors.tsv` without the group Axioms (MKTD1, `kernel_rules` in `mktd1_outline.ML`);
- after the rules come type declarations and constants. In MKTD1 the intervening "Variables and parameters"
  section distinguishes variables (Var), formula metavariables (Metavar), and the schematic
  theory parameter (Param). These sections include type declarations and constants the spec
  does not place (MKTD3: the kernel type formers LargeType, SmallType, Prop, Class, Nat, SetSort, Pi, Sigma, Id, Sum,
  List, Tree, W come first, from `kernelFormers` in `mktd3_symbol_references.ML`;
  kernel declarations whose type is a sort or a type family (`ListW : Type_0 -> Type_0`) are Typ,
  the other constants Symb; MKTD1: the sorts (kind Sort; a family of sorts such as Expression is
  Sort Schema), membership, class comprehension, and the primitive logical and syntactic notation,
  `mktd1_outline.ML`, `write_outline`);
- a symbol (kind Symb, formerly Con) is declared with its type at the metalevel
  (`Symb In : Class × Class → Fm`; MKTD3 `Symb In : Class → Class → Prop`); its notation, if
  any, is the separate command after it (`Notation In infix "∈"`; the forms are in NOTATION.txt, section 6;
  in MKTD3 the form is read off the printer's output for the symbol applied to variables, which follows as an example); explanations and notes are comments, starting with `#`,
  shown in the colour halfway between the outline's green and gray;
- nested sections are indented by 2 characters, with a line on the left; the lemmas proved for an
  entry are indented by the width of the number column (7 `ch`), so they start under the entry's kind
  and name;
- the download of an outline is a text file, `generated/MKTD1_outline.txt` and so on (`outline_text_file`,
  `outline_tree_text`): the same rows without numbers, the lines after the first indented by two or more,
  lemmas by four, section titles and remarks as comments. A system with a theory file of its own
  (ZFCT, ROCQ, LEAN, HoTT, AnTT) offers that file, which `./obelisk compile` checks;
- inside a section its own rows come first, sorted stably by kind: constants, axioms (and
  postulates), definitions, theorems and rules (types and constants before axioms) (the spec order holds within one kind); then its
  subsections, in spec order;
- a structure `{Name}` groups a constant with its axioms, definitions and theorems. Its rows get
  the derived names `Name__row` (innermost structure): the anchor id and tooltip on the page
  (`MKTD3_outline.html#Pairs__thm_dunaev_pair_injectivity`) and a comment `# Name__row` in the
  theory file. The derived names are for display only; the real names do not change.

Rules (checked by the generator):
- every name must exist, and an entry is placed at most once;
- an entry that is not placed appears in the section "Not yet sorted";
- MKTD1: every axiom is placed under the top-level section `Axioms` or inside a structure;
- MKTD1 lemmas: `lem_X_membership` belongs to `def_X` without being listed; congruence
  lemmas (built only when a proof needs them) form the collapsed section "Congruence rules";
  other unlisted lemmas go to the collapsed section "Other lemmas".

Mark a section [closed] only if, like a lemma group, it is not read on its own.

The readers see consecutive positions in the final outline, including declarations and nested lemmas.
Use stable names in references. A formula occurrence links to the declaring or defining row.
A row name opens its standalone page. MKTD1 definitions are grouped by subject before the axioms
and theorems that cite them. Keep each defining formula after its prerequisites.

MKTD1 uses Def Schema for registered binder definitions parameterized by a formula body.
The schema can be presented by a single formula quantifying over formula syntax.
