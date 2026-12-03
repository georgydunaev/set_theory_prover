# ASTRA-09: Commit hygiene; never commit generated files by hand

Status: partial: rules implemented in 5536be9; reviewer observation of the next ten commits remains pending
Reviewer: operator's local agent, 2026-12-03

## Evidence

- Commit messages without meaning: set_theory_prover `a9118d3 wip`, `211b7da 111`,
  `618326e wdv`, `2a626f7 efb`, `6d22f1d wipwipwip`; foundations `91a54ea wip`, `128e528 BBB`,
  `2ff379c CCC`, `4351c2d efb`. Several of them mix unrelated topics (211b7da: FACTBOOK, both
  model articles, kernel, universe definitions, tests, 15 tickets and `verify_kernels.sh` in one
  commit; 6d22f1d adds 8 kernel constructors under the message "wipwipwip").
- Generated files committed by hand: set_theory_prover `2a626f7` changes `books/output.txt`,
  `data/theory_database.json`, `data/theory_db_raw.json`, `dist/obelisk_catalog.html` (all
  `merge=generated` in `.gitattributes`); foundations `4351c2d` changes `generated/latex/*`
  (`generated/** merge=generated`); obeliskproofassistant.github.io has seven "Regenerate /
  Refresh ... from prover <sha>" commits by Astra on 2026-12-03.
  Rule: `PROJECT.dev.md`, "Two remotes, one history" and AGENTS.md section 7: generated outputs
  are written only by `tools/regen_site_detached.sh`.

## Task (rules from now on; do not rewrite published history)

1. One topic per commit; the message says what changed and why in one line
   (e.g. "MKTD2: add Transport into Prop (M2); equality postulates become closed terms").
2. Before committing run `git ls-files ':(attr:merge=generated)'` and make sure none of those
   files, nor `obeliskproofassistant.github.io/generated/`, is staged. Leave regeneration to
   the workspace (`regen_site_detached.sh`).
3. Kernel and documentation changes go in separate commits from ticket files.
4. Add these rules, in two or three lines, to `AstraTasks/README.md` under "Common rules".
5. (Added 2026-12-03, after 1d57d5c.) `bash tools/verify_kernels.sh` does not load the site
   generators. After renaming or removing a datatype constructor or any other name, also:
   - check every hit of `git grep -n '<old name>' program tools tests` and decide which
     datatype it belongs to (look at the `open` lines and the qualifier); rename only those;
   - run the export once: `cd program && poly -q --maxheap 3300 --use export_theory_db.ML
     </dev/null` (about 7 minutes, detached, never at the same time as another Poly/ML run),
     and do not commit what it writes (step 2).
   Add this rule to `AstraTasks/README.md` as well.

## Evidence added 2026-12-03

`1d57d5c` ("Rename NBG formula disjunction to TOr") also renamed two cases in
`program/nbg_html_generator.ML` that print MKTD2 terms (`open DependentSyntax`), where the data
sum is still `TSum`. The kernel gate passed (51 checks), but the site export stopped with
"Constructor (TOr) has not been declared" (regeneration run 20261203-214413). Fixed in 1672d12.

## Done when

README.md has the rules (including step 5), and Astra's next 10 commits follow them (checked by the reviewer with
`git log --author=ASTRA --stat`).
