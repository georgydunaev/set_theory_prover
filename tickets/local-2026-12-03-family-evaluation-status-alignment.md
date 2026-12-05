# Remove stale claims that the current family theorem is unguarded

**State:** resolved locally; GitLab #8150 (closed)
**Date:** 2026-12-03

The current source family_eval_thm_entry_fm and generated thm_family_evaluation
already require Family(F) and x in Dom(F). The existing foundations ticket
obelisk_family_evaluation_domain.md was closed, but README, the approach
inventory and the front guide still described the mismatch as unresolved.
Those three passages now match the source and report. The empty-default
prototype remains an explicitly different convention. No generated file was
edited and no remote synchronization is claimed.

Scope excludes Jech.

**Done when:** The front guide and inventory describe the current guarded family theorem without stale unresolved claims.
