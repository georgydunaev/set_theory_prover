# Ticket 7441 — Prover: Add proof timing telemetry logging to obelisk_cli.py
**Importance:** 5/10
**State:** opened
**Labels:** set_theory_prover, automated, fleet-ticket
**Assigned:** groq/openai/gpt-oss-120b

## Description
Log proof execution duration (seconds, theorem name, success status) into devsessions/proof_telemetry.jsonl when obelisk_cli.py check is run.

## Acceptance Criteria
1. Changes are tested and verified without introducing regressions.
2. Code follows repository invariants (Rule 5 zero committed secrets, Rule 6 atomic changes).
3. Ground-truth test commands pass.
