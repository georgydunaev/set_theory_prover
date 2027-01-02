# Presentation rules

How Obelisk entities are displayed: on the site (`obeliskproofassistant.github.io/ZFCT/`, `NBGT/`, `MKTDS/`, `MKTD1A/`, `MKTD2/`, `MKTD3/`, `BASE/`, `ROCQ/`, `LEAN3/`, `LEAN4/`, `HoTT/`, `DIHoTT/`, `AnTT/`, `HiObTT/`, `CuAgda/`, `SimplexTT/`, `ISABELLE/`, `Metamath/`; data in `generated/`),
in generated text files and in documentation. These rules are implemented by the SML generators
in `program/` (`NBGT_html_generator.ML`, `BASE_html_generator.ML`, `ZFCT_html_generator.ML`, `ROCQ_html_generator.ML`, `LEAN_html_generator.ML`, `MKTD1A_html_generator.ML`, `symbol_pages.ML`, `MKTD2_html_generator.ML`, `obt/site/type_theory_pages.ML` with `obt/site/mktd3_pages.ML`,
`export_{ZFCT,NBGT,MKTDS,MKTD1A,MKTD2,MKTD3,BASE,ROCQ,LEAN3,LEAN4,HoTT,DIHoTT,AnTT,HiObTT,CuAgda,SimplexTT,ISABELLE,Metamath}.ML`). What the entities *are* is defined in `../../FACTBOOK.md`; concrete notation
is in `../../NOTATION.txt`.

## System names

Name the system explicitly: NBGT, MKTDS, MKTD1A, MKTD2, MKTD3 or BASE, in prose, labels, and metadata. When several apply, list them with commas only: “MKTD1A, MKTD2, MKTD3”, “MKTD1A, MKTD3” (operator, 2026-12-09). The order is always ZFCT, NBGT, MKTDS, MKTD1A, MKTD2, MKTD3, BASE, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE, Metamath, and a page that shows one system at a time starts with MKTD1A (operator, 2026-12-17). NBGT and BASE are listed only where the statement is true of them. The theories ZFCT, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE, Metamath have no pedestal here; a text about all of Obelisk names them too. ROCQ, LEAN3, LEAN4 and ISABELLE are the theories; Rocq, Lean and Isabelle are the programs. Metamath is the name of the language and of the system; its program is called metamath-exe.

## One document, one part

Every section of the site has at most these parts: Mathematics, ZFCT, NBGT, MKTDS, MKTD1A, MKTD2, MKTD3, BASE, ROCQ, LEAN3, LEAN4, HoTT, DIHoTT, AnTT, HiObTT, CuAgda, SimplexTT, ISABELLE, Metamath (`tools/site_sections.py`). A document, a glossary entry or a design decision belongs to exactly one part (operator, 2026-12-14):

- Mathematics names theories, such as MK or NBG, and no system of Obelisk.
- What a pedestal has checked, and how a system states a theorem, is in a document of that system. It cites the mathematical document for the proof.
- A word that means different things in two systems has an entry in the glossary of each.
- The outline, the entries and the JSON file of Mathematics (site `mathematics/`) are generated from `docs/explain/papers/math/*.tex` by `tools/math_entries.py`; the PDF lane publishes them. Every definition and theorem environment there is one entry. So a definition or an axiom belongs into an environment, not into the text around it. Definitions and axioms that several papers need are in `class_theory.tex`. The theorems of the systems below a statement come from `docs/reference/formalised_statements.tsv`.
- Mathematics has a part only where there is mathematical content: not in Syntaxes, Rules and Tutorials.

## Mathematical texts

Criterion: a mathematician or logician who works on other topics can read the text without
other sources (operator, 2026-12-15). Papers, notes, glossary entries and design decisions obey:

1. **Define before use.** A notion beyond first-order logic, naive set theory and elementary
   algebra is defined (data and conditions) before its first use, or cited from a definition in
   the project. Naming a notion ("a hyperdoctrine", "a CwF") explains nothing.
2. **Define once.** A definition used by several documents is written in one document (its own
   PDF if needed, e.g. `docs/reference/models/categorical_definitions.tex`); the others link to it by
   number and do not repeat it.
3. **Every sentence carries mathematics:** a definition, a statement, a proof step, an example,
   or a reference. Sentences that only announce, motivate, summarise or reassure are deleted.
4. **Short sentences.** One claim per sentence. A formula is preferred to a paraphrase of it.
5. **One theory per statement.** A statement names the theory it is about (MK, NBG, NBGT, BASE,
   MKTD1A, MKTD2, MKTD3, or the metatheory). A statement about several theories names each and
   says how they are related (fragment, extension, interpretation). No theory is left implicit;
   one that is not covered is named with "not" or "open".
6. **Status is part of the statement:** proved here on paper, proved elsewhere (cited), checked
   by a named pedestal, or open (an obligation). Not "standard", "clearly" or "it can be shown".

## Sentences about syntax

How a sentence speaks about formulas, statements and proofs: glossary, sentences "in plain words", texts of rules, comments,
documents (operator, 2026-12-26; decision `systems/prose-quotation`). Precision comes before natural style. The kinds
are defined in FACTBOOK §6.

1. **Quotation signs.** Prose may use ‹ › and ⟦ ⟧ with the mechanics they have in MKTD1A. ‹x ∈ y› names a formula.
   Inside the signs ⟦𝛗⟧ inserts the formula that the letter 𝛗 names, and a letter for a class stays as it is. The signs
   belong to the prose, so they may be used about a system that has no quotation of its own.
2. **Name or sentence.** A letter 𝛗 : Fm is a name of a formula, ⟦𝛗⟧ is a sentence: "𝛗 has been derived", but "if ⟦𝛗⟧,
   then ⟦𝛙⟧". A compound formula is named by ‹¬⟦𝛗⟧›, not by ¬𝛗 or ‹¬𝛗›. 𝛗[t/x] is a name already, because substitution is
   a function on expressions; it gets no quotation signs.
3. **English quotation marks** name only words and strings: "kernel", the row "Theory". They contain no formula and they
   never group. Parentheses group, also around the two sides of "if and only if" when a side is a compound sentence. Backticks are typesetting and carry no meaning.
4. **"If … then" joins sentences** and reads ⟶ in a formula. "Implies" is avoided in rows about formulas
   and rules, because it is read both as ⟶ and as derivability. A rule is read "from a proof of S the rule makes a proof of S′" or "if 𝛗 has been
   derived, then 𝛙 may be derived". A row that reads one formula does not speak of deriving or concluding.
5. **One kind for each noun:** class, formula, statement, proof, rule, name, code. A premise is a proof, and what it
   proves is a statement. The conclusion is the formula after ⊢ in a statement, not the statement that a proof proves.
   The code of a formula is a set, not a formula: "z is the code of an axiom", not "z is an axiom".
6. **Letters** are introduced with their kind, a sentence has a verb, and a numbering says where it starts. Where an
   equation is exact and short, it stands instead of the sentence. A list operation has its exact word: Γ ++ Δ is Γ
   concatenated with Δ (operator, 2026-12-27).
7. **No "meta-meta".** Give the sort; its metalevel is the number of `.Expression` layers.
8. A sentence "in plain words" says what the formula says and claims no more than it. It does not repeat the status of
   the entry (proved, assumed, defined), which has its own row.
9. **A formal rule is no sentence.** The place of a rule holds the statement or the equation that the pedestal computes. A
   description such as "the statement that the definition has" is not a rule. Words that are needed stand in the reading
   (operator, 2026-12-27).
10. **A formula before prose.** What a formula says as easily as a sentence is written as a formula: `¬IFV(y, ψ)`, not "y must
   not occur free in ψ"; `1 ≤ k ≤ n`, not "k is a number from 1 to n" (Morty, 2026-12-30). The notation is that of FACTBOOK §6, and
   its signs are links, so that a reader who does not know them finds the explanation. A sentence stays where the formula would need a
   notation that is made for this one place.

`tests/test_prose_quotation.py` finds some violations of rules 1 to 4, and of rule 9 in `proof_constructors.tsv`. It cannot decide whether a sentence is true or
names the right kind.

## Publication URLs

Give each published resource one URL. When moving or replacing it, update callers and remove the retired path and its redirects. Old names and addresses are not kept anywhere: no redirects, aliases, fallbacks or old-to-new tables; old links may break (operator, 2026-12-09). The system pages live at the site root: `/NBGT/index.html`, `/MKTD1A/entries.html`, `/MKTD2/outline.html`, `/MKTD3/outline.html`; the glossary and the design decisions at `/glossary/<part>.html` and `/decisions/<part>.html`; data files in `/generated/`. Move a file with `git mv` in a commit of its own before editing it, so that git follows the rename.

## Generation

- Everything in `ZFCT/`, `NBGT/`, `MKTDS/`, `MKTD1A/`, `MKTD2/`, `MKTD3/`, `BASE/`, `ROCQ/`, `LEAN3/`, `LEAN4/`, `HoTT/`, `DIHoTT/`, `AnTT/`, `HiObTT/`, `CuAgda/`, `SimplexTT/`, `ISABELLE/`, `Metamath/` and `generated/` of the site is written by the SML generators.
  Never edit it by hand, never post-process it with scripts or regular expressions (except the steps of `tools/publish_pages.py`, which resolve links
  and cut large outlines into parts), and never use
  CSS or JS to hide or swap formula tokens (whole rows may be hidden, see "Formulas").
- Regenerate with
  `bash tools/export_site.sh`
  (about 7 minutes; run detached). Do not edit generator sources while it runs: it reads them
  late.
- Every generated file starts with a comment naming its sources, its generator and the exact
  regeneration command.

## Rows of an entry page

- A row stands on a page when it says something about that entry. What holds for every entry of a kind is said once, in
  the glossary ("Reading an entry page"), with what a page without the row means. A status that is not the usual one is
  always shown (operator, 2026-12-27).
- The rows that say what the entry states come first: name or title, the sentence in words, the statement with its
  parameters and conditions, and the rules of a type declaration. Number, classification and "In Systems" follow, then the rest (Morty, 2026-12-30).
- The last row of every entry page is "Question": a link that opens an issue on GitHub with the name of the entry filled in
  (`program/shared/html/entry_question.ML`; Morty, 2026-12-30). It is the exception to the first rule of this section.
- On a phone each label stands above its value (`css/obelisk_pages.css` of the site); no row is left out there.

## Formulas

- A statement has at most 160 signs: a name, a number, a variable or a parenthesis counts as one (operator, 2026-12-24; `tools/check_statement_sizes.py`). A larger one is split: name its parts by definitions, and prove a long conjunction as several theorems. The entries that were larger when the limit was set are in `tests/oversized_statements.txt`; no name is added there.

- A formula is shown in Unicode and in ASCII, never in LaTeX. On the page of an entry or a symbol the ASCII forms and the
  rows "Formula with Sorts" are hidden at first; the buttons "Show ASCII" and "Show sorts" show and hide them (operator,
  2026-12-28; `js/formula_display.js` and `css/formula_display.css` of the site). Without JavaScript they are visible. Every token of both is a link: a symbol to its page, a variable, a parenthesis or a colon to its declaration or to the page that explains it;
  the ASCII form is text in the file, and `js/formula_display.js` gives it the links of the Unicode form (decision `mktd1/ascii`).
- ASCII formulas put spaces around binary infix operators (`" in "`, `" /\\ "`, `" --> "`). Arrows of one group have the same number of dashes or equality signs (`-->`/`<-->`, `->`/`<->`, `=>`/`<=>`); in Unicode each arrow is one symbol (`⟶`, `⟷`); `NOTATION.txt` §1.3.
- The outlines of the libraries print the operations of a structure as signs: `x + y`, `-x`, `|x|`, `x ≤ y`, `0`, and `c ⋅ x` for a number times a vector
  (Morty, 2026-12-30; decision `mktd3/scaling`). The sign links to the operation and its tooltip names the structure. The definition of an operation shows its name.
- In a displayed proof every word, sign and variable is a link too: a word such as `by` to its own page, a variable to the place that binds it (Morty, 2026-12-31; decision `systems/proof-words`). A new
  word of a proof language needs its entry in `docs/reference/proof_words.txt`.
- A variable, a parenthesis, a comma or a colon in a formula may be a link, but no text calls it a symbol: a symbol is a symbol of a
  mathematical theory or of its logic, such as `∈`, `isSet` or `∀` (Morty, 2026-12-30). The others are called by their names: variable, parenthesis,
  bracket, comma, colon, or together notation. A variable leads to its declaration, a parenthesis to the entry of the symbol whose arguments it encloses, and
  a colon to the glossary entry "Judgement" or to the page of the notation.
- Bound variables default to type `Class`: `{x : Class | φ(x)}`, never `Set`.
- Side conditions are printed directly, for example `Fm.FFI((t:X.Expression), x, (𝛗:Fm))`,
  `NFV(X, x, (𝛃:Fm))`, `(t : X)`, `(x : Variable)`. They are never wrapped in antiquotation brackets
  `⟦…⟧`.
- Every printed row carries a small badge with the metalevel of what it shows (FACTBOOK §6): `1` for
  a formula, the formula with sorts and a side condition, `2` for judgments.
- In plain-text rule displays, premises and conclusion are separated by the inference bar ` ─── `,
  not by `⊢`.

## Variables and tooltips

- Binders are coloured like bound variables (`BOUND_OBJ_VAR_COLOR`, `ansi-light-yellow`).
- Tooltips: a free occurrence reads `"Free class variable x"`, a bound occurrence reads
  `"Bound class variable x"`, and a binder reads `"Bound class variable x (binder)"`. Never use
  "free class" or "bound class" (FACTBOOK §4).
- On a page, the first symbol link with a given tooltip carries it as `title`; later links with
  the same tooltip carry `data-tip="k"`, an index into one hidden table at the end of the page,
  and a short script copies the tooltip back when the page loads (`htCompactSymTips` in
  `program/shared/html/htmltags.ML`, applied to every page by `write_file`; #8184).

## Pages

- Index pages (`MKTD1A/entries.html`, `proofs.html`, `dependent_types.html`, `metatheory.html`, `MKTD1A/proofs/index.html`,
  `MKTD3/library.html`) list names by section and link to the entries' own pages. The table of an entry (its
  statement, formula with sorts, proof term, what the proof uses) is only on the entry's own page: no page holds the
  tables of several entries. A link to an entry in a formula leads to its own page.
- The page of one entity (entry, lemma, record, symbol, declaration, derivation, proof) has no header: no title, no
  navigation, no provenance line. Its title is the title of the browser tab. Index pages and outlines have a header.
- The own page of an axiom, definition, lemma or theorem has the row "Used by": how many proofs cite it themselves, and links to
  them, the most used first; more than 20 are folded. Each system whose proofs are kept has a page of its most used entries
  (`program/shared/html/used_by.ML`).
- The own page of a theorem has the row "Axioms used", with links, in a system that has axioms: what it counts is the decision `systems/axioms-used`.
- The own page of an axiom or theorem that several systems have shows the field "In Systems": all six
  systems, each one that has the statement linked to its outline row. Which entries state the same
  thing is defined only in `program/shared/html/shared_theorems.ML`; add a row there when a system gets a
  theorem that another one already has.
- Every distinct symbol has its own page `MKTD1A/symbols/<slug>.html` or `MKTD3/symbols/<slug>.html`. The two exceptions are
  paired delimiters (`( )`, `[ ]`, `{ | }`, `‹ ›`, `⟦ ⟧`, `⦃ ⦄`, `⟨ ⟩`, `let … in`,
  `CIF … THEN … ELSE … FI`), which share one page, and letters used as variables
  (`MKTD1A/symbols/variables.html`, `MKTD1A/symbols/formula-metavariables.html`).
- Refer to theorems and definitions by their stable names. Generate positional numbers only for outlines and entry displays.
- Place each definition or declaration before its first use in the outline. Number rows consecutively in reading order. An outline formula links each declared symbol to its defining or declaring row. The theorem name links to its standalone page.
- Status words such as "Verified" are printed only when they come from a pedestal check during
  generation, never from hand-written strings. A theorem is "Verified" only when its linked pedestal
  witness proves exactly `(ℱ, [] ⊢ formula)` of the entry (`check_witness` in `mktd1_entry_data.ML`);
  only such a witness is displayed as the entry's proof (proof term, axioms and definitions used).

## Discouraged usage

An entry whose use is discouraged (decision `systems/discouraged-usage`) shows the reason by its name, linked to the
glossary, and links to the entries to use instead; the page of each of those links back. The outline shows it as a comment
under the entry, with the same links; a list of entries that a row above has already is not repeated, and the comment links to
that row. No page adds a reason in prose.

## Comments

An explanation is written once. A comment that needs it links to it: to a row of the outline or the page of an entry
(`<<thm_union>>`), a glossary entry (`[[discouraged-usage]]`), a design decision (`[[decisions:mktd1/pair-interface]]`) or a file of the site.
The markup is that of the glossary (top of `docs/reference/glossary.txt`), and an unknown target stops the export. It can be
used in the sentences "in plain words" and in the comments that `mktd1_outline.ML` writes. In a note of `entries.ML` the
name of an entry becomes a link by itself.

A comment is green, with its `#`. The formulas, the symbols and the links in it are not: they have the colours that they have elsewhere (Morty, 2026-12-30).

The statements of an outline have one colour for each role: variable, type, function, binder, relation. In MKTD1A the printer sets it
(`program/shared/libs/colors.ML`); in MKTD3, MKTDS and the libraries over them `js/formula_display.js` of the site does (`signRole`).
MKTDS and Selector proofs have two roles more, connective and quoted name; there every letter is a link, a metavariable to the glossary.

A definition of Selector proofs has its comment in `docs/reference/selector_proofs_comments.txt`. A statement of this library that is longer than a
line is broken at its connectives (`tools/statement_lines.py`), and a copied one is one line again.

The outlines of the systems that have only a theory file (`program/obt/`) take their sections of theorems from its headings `# ==== title ====`, and the
comment above a theorem or a definition of the file stands in its entry. So a heading names a subject, and a comment says something to a reader of the outline.

The rules of a type are one entry of the kind `TypeDeclaration`, in its place among the other entries, and each rule has a full name,
such as `Sum.intro.1` (Morty, 2026-12-30; decision `systems/type-declarations`). No outline repeats them elsewhere.

The comment of a rule has one sentence, or one condition, on each line (Morty, 2026-12-30). Its first line gives the sorts of the letters:
`Γ, Δ : Ctx;  φ : Fm`. Formulas may stand in it, and their signs are links as in the rule itself. A letter leads to its sort, a word that
names a sort, a notion or a rule leads to its page at its first occurrence in the comment. For MKTD1A the texts are in
`docs/reference/proof_constructors.tsv`, and `tools/constructor_notation.py` makes the links; `tests/test_rule_comments.py` checks both.

## Text style (all projects)

- No emojis in UI, headers, links, badges or documentation. The one exception is `‼` next to the
  cross-site links between `obeliskproofassistant.github.io/about.html` and
  `georgydunaev.github.io/aboutme.html`, documented in the `.dev.md` file next to each page.
  Mathematical symbols (`∀ ∃ ∈ ⊆ ⟦ ⟧ ⊢ ⟹` and so on) are not emojis.
- No arrows (`→ ← ↑ ↓`) in names, titles, buttons or link text. Inside formulas arrows are syntax.
- Link text is a short name (`MKTD1A`, `MKTD3`), not a definition.

## Report freshness

Run `python3 tools/check_references.py` from set_theory_prover after export.
It first compares the reports and their source fingerprint with the current checkout, then checks index references.
The certificate `PEDESTAL_PASS.json` names the last commit that passed the full site run (operator, 2026-12-28), so it
may be older than the pages. This records build provenance, not a proof of semantic soundness.
