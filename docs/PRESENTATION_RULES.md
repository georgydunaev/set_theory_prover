# Presentation rules

How Obelisk entities are displayed: on the site (`obeliskproofassistant.github.io/generated/`),
in generated text files and in documentation. These rules are implemented by the SML generators
in `program/` (`html_generator.ML`, `symbol_pages.ML`, `nbg_html_generator.ML`,
`export_theory_db.ML`). What the entities *are* is defined in `../FACTBOOK.md`; concrete notation
is in `../NOTATION.txt`.

## System names

Use MKTD1 or MKTD2 in prose, labels, and metadata. Write “MKTD1 and MKTD2” when both apply.

## Publication URLs

Give each published resource one canonical URL, and update callers when it moves. A renamed entry keeps its former names as links: the HTML generator writes an anchor and a redirect page for each former name (operator, 2026-11-28 and 2026-12-05; `docs/decisions.txt`, entry-names). Files that only other sources read, such as the LaTeX statement files `latex/<name>.tex`, are written under the current name only, so a rename leaves no stale copies (#8208).

## Generation

- Everything in `obeliskproofassistant.github.io/generated/` is written by the SML generators.
  Never edit it by hand, never post-process it with scripts or regular expressions, and never use
  CSS or JS to hide or swap formula tokens.
- Regenerate with
  `cd /botworkspace/set_theory_prover/program && poly -q --maxheap 3300 --use export_theory_db.ML </dev/null`
  (about 7 minutes; run detached). Do not edit generator sources while it runs: it reads them
  late.
- Every generated file starts with a header naming its sources, its generator and the exact
  regeneration command.

## Formulas

- Every token of a Unicode, LaTeX or ASCII formula is a link to its symbol page.
- ASCII formulas put spaces around binary infix operators (`" in "`, `" /\\ "`, `" --> "`).
- Bound variables default to type `Class`: `{x : Class | φ(x)}`, never `Set`.
- Side conditions are printed directly, for example `Fm.FFI((t:X.Expression), x, (𝛗:Fm))`,
  `NFV(X, x, (𝛃:Fm))`, `(t : X)`, `(x : Variable)`. They are never wrapped in antiquotation brackets
  `⟦…⟧`.
- Every printed row carries a small badge with the metalevel of what it shows (FACTBOOK §6): `1` for
  a formula, its scheme of types and a side condition, `2` for judgments.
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
  `program/htmltags.ML`, applied to every page by `write_file`; #8184).

## Pages

- List pages (`mktd1_entries.html`, `sections/sec-<n>.html`) show formulas and a "Scheme of Types" row. The
  "Proof Term" and "SML Kernel AST" rows appear only on an entry's own page
  (`generated/proofs/<Name>.html`).
- Every distinct symbol has its own page `generated/symbols/<slug>.html`. The two exceptions are
  paired delimiters (`( )`, `[ ]`, `{ | }`, `‹ ›`, `⟦ ⟧`, `⦃ ⦄`, `⟨ ⟩`, `let … in`,
  `IF … THEN … ELSE … FI`), which share one page, and letters used as variables
  (`symbols/variables.html`, `symbols/formula-metavariables.html`).
- Status words such as "Verified" are printed only when they come from a kernel check during
  generation, never from hand-written strings. A theorem is "Verified" only when its linked kernel
  witness proves exactly `(𝘍, [] ⊢ formula)` of the entry (`check_witness` in `html_generator.ML`);
  only such a witness is displayed as the entry's proof (proof term, axioms and definitions used).

## Text style (all projects)

- No emojis in UI, headers, links, badges or documentation. The one exception is `‼` next to the
  cross-site links between `obeliskproofassistant.github.io/about.html` and
  `georgydunaev.github.io/aboutme.html`, documented in the `.dev.md` file next to each page.
  Mathematical symbols (`∀ ∃ ∈ ⊆ ⟦ ⟧ ⊢ ⟹` and so on) are not emojis.
- No arrows (`→ ← ↑ ↓`) in names, titles, buttons or link text. Inside formulas arrows are syntax.
- Link text is a short name (`MKTD1`, `MKTD2`), not a definition.

## Report freshness

Run `python3 tools/check_references.py` from set_theory_prover after export.
It first compares the generated `KERNEL_PASS.json` source revision and source
fingerprint with the current checkout, then checks index references. A stale
or absent certificate is a failure even if names and statuses match. The SML
exporter publishes that certificate only after revalidating its source snapshot.
This records build provenance, not a proof of semantic soundness.
