# Pages, outlines and libraries

## Pages
- ASCII rows and rows with sorts are hidden at first, behind the buttons "Show ASCII" and "Show sorts" (G, #163).
- `check_notation_links.py` was older than the pages when the first complete run used it (2026-12-31): a sign of a rule may lead
  to the page of its notation, and `def_class_conditional` is a definition and no schema. It is repaired.

## Order of the MKTD1A outline (decision `mktd1/outline-order`)
- Symbols used in axioms and rules, axioms, rules, then the rest from small to large; exceptions are allowed.
- A new theorem goes into its subject after everything its proof cites. A definition goes into the subject that uses it,
  or into the first part if an axiom or rule uses it.
- `tests/test_outline_order.py` skips MKTD1A until the site has the new data form. To check earlier:
  `bash tools/heap_debug.sh save`, then `gen` (about 9 minutes together), and compare `build/heap/MKTD1A/proofs/*.json`
  with `program/mktd1/outline.txt`.

## Outlines in parts (decision `mktd1/outline-parts`)
- Only the pages are cut; downloads stay whole.
- A program that needs a whole outline must read `outline_parts.published(site, system)`, not `SYSTEM_outline.html`, which
  is part 1 only.
- Test the viewer's reload over http, not file://, because of sessionStorage.

## Libraries (decisions `mktd3/libraries` and `mktds/library`)
- Analysis, Functional analysis and Differential geometry over MKTD3, and Selector proofs over MKTDS, are libraries, not
  systems: outlines only, no models, no repeated theorems.
- A new file in `texts/` gets a chapter and a title in `docs/reference/library_outlines.txt`, after the files it uses.
  Without a line it appears in the last chapter, "Further files". A formalised statement of the lecture notes gets a row
  in `docs/reference/formalised.tsv`.
- Publish by hand, about a minute, in this order: `python3 tools/papers_index.py docs/explain/papers SITE/papers`,
  `python3 tools/library_outlines.py SITE`, then `outline_standalone.py` and `outline_pdfs.py` with
  `SITE Analysis FunctionalAnalysis DifferentialGeometry`, then the site's link checker.
- Selector proofs alone: `python3 tools/library_outlines.py SITE SelectorProofs`. The rows come from
  `program/mktds/site/library_rows.ML`; a new theorem goes into `library_entries` of `mktds_theorems.ML`.
- The published MKTDS pages repeat an older 28 of these theorems until the next site run.
