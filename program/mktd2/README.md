# MKTD2

The part of MKTD3 that can be modelled inside MKTD1A; defined in `../../FACTBOOK.md` section 1.
MKTD2 has no pedestal of its own: it shares the MKTD3 pedestal, and a record is in MKTD2 when
`mktd2_classification.ML` says so. Every MKTD2 record is also an MKTD3 record.

- `mktd2_classification.ML`: the classification; `site/`: the MKTD2 pages.
- `mktd2_proof_words.ML`: the export of the entries of MKTD2 to the checker written as a theory file (`../obt/checkers/mktd2_checker.obt.dev.md`).
- Report: `tools/mktd2_strict_report.ML`.
- May load: `shared/`, `mktd3/`.
