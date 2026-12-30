---
name: MKTD3 pages from the theory file (#9)
description: How MKTD3 pages are printed since PR 104; what is left of #9
---
- Merged 2026-12-28 (PR 104): the MKTD3 pages are printed from MKTD3.obt by program/obt/site/mktd3_pages.ML, with the printer of ROCQ and LEAN. The earlier note that only a comparison was left was wrong: the printer and the labels did not exist.
- #9 is finished and closed. Morty approved the deletion of the old generator 2026-12-28; it was deleted in commit ec0e8f5, on main. Checked 2026-12-29: the MKTD2 pages are identical before and after it.
- Not a loss by mistake, told to Morty: no separate proof pages, no MKTD3_library.md, no MKTD3_outline.txt, no syntax tree row, no second form of the proof of thm_a03.
- The symbol pages MKTD3/symbols/ are written by the export of MKTD2.
- The site itself changes with the next site run.
- For scratch renders set OBELISK_GEN_DIR too: without it an export deletes retired files in the real clone of the site.
