# Regenerate canonical graph reports from the corrected class-quantified definitions

**State:** resolved locally; GitLab #8142 (closed)
**Date:** 2026-12-03
**Priority:** high
**Affected repositories:** set_theory_prover, foundations, obeliskproofassistant.github.io

## Confirmed inconsistency

At prover commit 618326e, program/mktd1/library/universe_definitions.ML:3841 defines
def_von_neumann_stage_graph by comprehension of z satisfying a universal implication
over class-function witnesses. def_set_rank_graph uses the same construction.
The foundations manuscript, 150_ordinals.tex, proposition
prop:canonical_hierarchy_graph_scope, explains this corrected scope.

At website commit fc1e45f1, generated/theory_db.json still displays
`VStageGraph = intersection {V | ClassFunc(V) and VStageLaws(V)}` and
`SetRankGraph = intersection {R | ClassFunc(R) and SetRankLaws(R,VStageGraph)}`.
Both the top-level entries and nested sections contain the old formulas.
Collecting graphs as members of a class restricts them to sets; quantifying over
class witnesses inside comprehension does not. This is a semantic difference,
not a notation change. A successful reference check against this stale database
does not validate agreement with current source.

## Work and acceptance

Run the required kernel gate and regenerate the site through the SML exporter
from an identified source commit. Review both JSON representations, text reports,
and symbol pages for the corrected formulas. Do not hand-edit generated files.
Add a freshness/provenance check that detects a changed definition even when its
index name, number, and Verified status stay unchanged. Document which source
revision the published report represents. Check references and links afterward.

This does not discharge witness existence or canonical laws; those remain in
[canonical-graph-realization](local-2026-12-03-canonical-graph-realization.md).
The exporter environment dependency is tracked in
[workspace-migration](local-2026-12-03-workspace-migration.md). Jech is excluded.

## Resolution (2026-12-03)

The SML exporter regenerated the website from source commit
`0c3c2401715ad2aee778d7590b9bbdcc075637ce` after the kernel gate passed.
Both top-level entries and nested sections now display class-quantified
comprehensions for the stage and rank graphs. The generated certificate records
that revision and its source fingerprint. check_references.py now rejects absent
or stale provenance before comparing names and statuses; regression tests cover
changed definition bytes under the same commit and missing certificates.
The post-export freshness/reference check passed across the book, website, and
prover documentation. No generated formula was hand-edited.

**Done when:** A source-fingerprinted export displays the corrected class-quantified definitions in all report representations and passes the freshness/reference checks.
