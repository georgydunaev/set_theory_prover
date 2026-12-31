# Outline sections

`program/mktd1/outline.txt` defines the sections of the generated MKTD1A outline
(`MKTD1A/MKTD1A_outline.html`; short name `MKTD1A/outline.html`), read by `html_common.ML` (`read_outline_spec`,
`outline_tree`). The MKTD2 and MKTD3 outlines take their sections from the `section` and `subsection` lines of
`program/mktd3/theories/library.mktd3` and the files it uses (`read_nbg_outline_spec`), in the order of checking.
The generators supply the rows.

```
# comment
= Section title               one "=" per level; expanded on the page
== Subsection [closed]        [closed]: collapsed on the page
== Pairs {Pairs}              {Name}: the section is a structure (see below)
= Symbols {signature}         {signature}: the section holds only declarations and definitions (see below)
[pedestal]                    a place for rows that the generator supplies (see below)
entry_name                    places an entry or a constant
```

Layout:
- only sections nest. A definition, a lemma and a theorem are rows of one form; a lemma stands before the
  theorems whose proofs cite it, and no row is grouped under another one;
- every section is expanded by default except "Congruence rules" and "Other lemmas";
- MKTD1A has the order of decision `mktd1/outline-order`: types, variables and constants; the definitions that the axioms
  and rules use; the axioms; the rules; then the subjects by size, each one beginning with its own definitions;
- the rules of a type are one row of the kind TypeDeclaration, below its name, each with a name such as `Sum.intro.1` (decision
  `systems/type-declarations`; ZFCT, MKTD1B, MKTD2, MKTD3, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE,
  Metamath). In MKTD3 the line `type NAME;` of a `.mktd3` file places it. In MKTDS the rules of a connective or quantifier stand in the
  same way under the form of its symbol, with their own names, such as `impI`; the rules that belong to none are the section "Other
  inference rules" after the definitions. The other systems have rules without types: the records "Inference rules" of the generator
  (NBGT, BASE), or the rows of
  `docs/reference/proof_constructors.tsv` without the group Axioms (MKTD1A, at the place `[pedestal]`; `pedestal_rules` in `mktd1_outline.ML`, with links and comments from
  `tools/constructor_notation.py`);
- after the rules, and in MKTD1A at the beginning, come type declarations and constants. In MKTD1A the intervening "Variables and parameters"
  section distinguishes variables (Var), formula metavariables (Metavar), and the schematic
  theory parameter (Param). These sections include type declarations and constants the spec
  does not place (MKTD3: the pedestal type formers LargeType, SmallType, Prop, Class, Nat, SetSort, Pi, Sigma, Id, Sum,
  List, Tree, W come first, from `pedestalFormers` in `mktd3_symbol_references.ML`;
  pedestal declarations whose type is a sort or a type family (`ListW : Type_0 -> Type_0`) are Typ,
  the other constants Symb; MKTD1A: the sorts (kind Sort; a family of sorts such as Expression is
  Sort Schema), membership, class comprehension, and the primitive logical and syntactic notation,
  `mktd1_outline.ML`, `write_outline`);
- a symbol (kind Symb, formerly Con) is declared with its type at the metalevel
  (`Symb In : Class × Class → Fm`; MKTD3 `Symb In : Class → Class → Prop`); its notation, if
  any, is the separate command after it (`Notation In infix "∈"`; the forms are in NOTATION.txt, section 6;
  in MKTD3 the form is read off the printer's output for the symbol applied to variables, which follows as an example); explanations and notes are comments, starting with `#`,
  shown in green; their formulas and links have their usual colours. In MKTD1A a comment may have links, to rows of the
  outline too (`LinkedComment` in `mktd1_entry_rows.ML`; `docs/want/PRESENTATION_RULES.md`, "Comments"); the text file
  shows their labels;
- under a symbol a comment leads to the axioms that define it (`defining_axioms.ML`; the corrections of the rule are in
  `docs/reference/defining_axioms.txt`; decision `systems/defining-axioms`). every system with axioms has these comments, and the
  libraries have them from the lines `# Defining SYMBOL: LAW, LAW` of their theory files (`tools/library_outlines.py`);
- the numbers stand in a column at the left edge (`.ol-num` in the site's `css/obelisk_pages.css`), one character wider
  than the longest number of the page (`outline_number_width` in `html_common.ML`); a nested section has no indent: its
  title, its notes and its rows start where those of the section around it start;
- `Proof.` and, below an unfolded proof, `QED.` have no indent of their own: they start where the kind (`Lem`,
  `Thm`) of the row they belong to starts, which depends on the section the row is in;
- `tools/publish_pages.py` cuts an outline above 600,000 characters into parts, `outline.html`, `outline-2.html` and so on
  (`tools/outline_parts.py`, decision `mktd1/outline-parts`). The generators write whole outlines, and links to a row are
  always `outline.html#NAME`;
- the download of an outline is a text file, `generated/MKTD1A_outline.txt` and so on (`outline_text_file`,
  `outline_tree_text`): the same rows without numbers, the lines after the first indented by two or more,
  section titles and remarks as comments. A system with a theory file of its own
  (ZFCT, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE, Metamath) offers that file, which `./obelisk compile` checks;
- inside a section its own rows come first: types, constants, axioms (and postulates), then definitions,
  lemmas, theorems and rules in spec order; then its subsections, in spec order;
- a structure `{Name}` groups a constant with its axioms, definitions and theorems. Its rows get
  the derived names `Name__row` (innermost structure): the anchor id and tooltip on the page
  (`MKTD3_outline.html#Pairs__thm_dunaev_pair_injectivity`) and a comment `# Name__row` in the
  theory file. The derived names are for display only; the real names do not change;
- a signature `{signature}` introduces symbols: it holds only types, constants and definitions, with the lemmas `lem_X_membership` that
  follow their definitions, and the generator refuses any other row in it. It gives no derived names: a row keeps those of the structure around the signature;
- a place `[name]` is a line of its own. `[pedestal]` (MKTD1A) is the subsection with the rules of the pedestal.
  `[membership]` is where the lemmas `lem_X_membership` of the definitions above it stand, because their proofs cite
  axioms that come after those definitions.

Rules (checked by the generator):
- every name must exist, and an entry is placed at most once;
- an entry that is not placed appears in the section "Not yet sorted";
- MKTD1A: every axiom is placed under the top-level section `Axioms` or inside a structure;
- MKTD1A: no proof cites a later row, also not through a lemma that is not placed (`tests/test_outline_order.py`, not the generator);
- MKTD1A lemmas: `lem_X_membership` follows `def_X` without being listed, or stands at the place `[membership]` if `def_X` is above it; congruence
  lemmas (built only when a proof needs them) form the collapsed section "Congruence rules";
  other unlisted lemmas go to the collapsed section "Other lemmas".

Mark a section [closed] only if, like "Congruence rules", it is not read on its own.

The readers see consecutive positions in the final outline, including declarations and lemmas.
Use stable names in references. A formula occurrence links to the declaring or defining row.
A row name opens its standalone page. A subject of MKTD1A begins with its definitions, before the
theorems that cite them. Keep each defining formula after its prerequisites.

MKTD1A uses Def Schema for registered binder definitions parameterized by a formula body.
The schema can be presented by a single formula quantifying over formula syntax.

## Lines of a derivation

An outline and the proofs in it are lines of a formal language (decision `mktd1/derivation-lines`). Text for the reader
is a comment, a line or the end of a line that starts with `#`; what a form means is explained here, not on the pages.
A derivation of the MKTD1A pedestal is published as data, `MKTD1A/proofs/<NAME>.json`, and the page
`MKTD1A/derivation.html?name=NAME` draws it in the browser (`js/derivation.js` of the site). The page has these lines:

```
# unchecked postulates: NAME, ...        only if the proof uses some
§1 = FORMULA                             a name of a formula
¶1 = TERM                                a name of a class term
Γ1 = [FORMULA;...]                       a name of a context
5 RULE (thm_name, 4) : (THEORY,Γ1⊢FORMULA)
```

- A step has a number, the rule, its premises and its sequent. RULE is a rule of the pedestal, without the `P` and `_prf`
  of its constructor, with the name of the definition for a definition rule; or a proof alias.
- A premise is an earlier step of the same derivation or a named result, never a step of another derivation.
- A sequent has one step. Every step is used by the last one, which is the conclusion (`#conclusion`).
- A name stands for the text after its `=`, in brackets where the text would need them: with `§1 = A∧B`, `§1⟶C` is
  `(A∧B)⟶C`. The line of a name stands before the first line that uses it, and it may use earlier names.
- A context, formula or term has a name if it is written more than once, has at least 40 characters with all names
  written out, and the derivation gets shorter by the name (decision `mktd1/derivation-names`). No variable in it is
  bound outside it. The last step is written without names.

The data is written from the types of `program/mktd1/site/derivations.ML`, and the sort of each part is given by the type of
its JSON value, so that nothing has to be recognised in a text (decision `mktd1/derivation-data`):

- `postulates` and `lines`. A line is a name or a step.
- A name is an object with one field, `context`, `formula` or `term`, and its text. The page shows the names of each sort
  with a sign and a number of their own, counted from 1: `Γ1`, `§1`, `¶1`.
- A text is a string, or a list of strings and numbers: a string is shown as it is, the number `k` is the `k`-th name of the
  file (all sorts counted together), and `-k` is the same with brackets around its text.
- A step has `rule` (a constructor of `Prf_p`; with `definition`, the name of the definition) or `alias` (a proof alias),
  `premises` (a number is a step, a string is a named result), and `sequent`: the texts of the theory, the
  context and the formula.

`program/mktd1/site/derivation_reader.ML` reads the data and writes all names out. It refuses a name that is used before its
line. The export reads every file back and stops if a rule, a premise or a sequent differs from the proof.
