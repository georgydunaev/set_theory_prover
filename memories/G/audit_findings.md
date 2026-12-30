# Audit of 28 and 29 December 2026

Bugs and contradictions in the prover, the book and the site. Every finding became an issue; the issues are the record.
All of them are closed: 115 to 172 in the prover, 4, 5, 6 and 8 in foundations.

## Do not raise again
- Rejected by G: the wrong folder in line 87 of `docs/want/PRESENTATION_RULES.md`, GitLab as tracker in `README.md`, and that
  `/botworkspace/AGENTS.md` is in no repository. They were written for work on G's laptop.
- Deliberate: the rows for `Model`, `mu_A`, `Emb`, `NFV` and `Fresh` in the symbol explanations are notation of the
  metatheory, not dead rows.
- `foundations/pictures/olddemo` and `320_*.tex` are G's own material.

## What G decided
- Goal 8 asked for LaTeX on entry pages, the page rules forbid it: the goals were corrected, not the rule (#115).
- `Dec` was described but had been removed: delete the description, do not implement it (#125).
- `SideCond_eval` was deleted, not repaired (#129).
- Taken under the 10-second rule: the soundness proof in the model paper of MKTD3 is repaired with Aczel's coding (#131);
  the core target `thm_universal_class_is_class_universe` may use global choice, Tarski's axiom and regularity
  (foundations #6).

## Lessons
- #124: a function of the MKTD3 pedestal was visible outside it and unchecked, and after one call the checker accepted a
  proof of False. Look first at what a pedestal exports.
- #136: the gate counted skipped tests as passed. Read which tests skipped themselves.
- #147: `peano_inductive_recursion.ML` assumed seven facts that could be proved.

## Read without finding more
All book chapters except parts of 010 and the ends of 199 and 250; the pedestals of all systems; the rule, syntax and model
papers (Rocq only in part); `FACTBOOK.md`, the glossary and the decisions; nearly all of `texts/` as of 2026-12-29; the
page generators and nearly all small tools. The arXiv papers of 2024 to 2026 that the documents cite exist, with the
titles and authors given; the older journal papers were not looked up. Later changes were not audited.
