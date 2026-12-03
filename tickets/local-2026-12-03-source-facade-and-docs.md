# Unify ODL source entry points and current architecture documentation

**State:** implemented; local, not synchronized remotely
**Date:** 2026-12-03

The older ObeliskCompiler facade used opaque sequential contexts and reported
every TypeDecl as Type0 even when checkDecl inferred a larger sort. Delegate it
to the same opaque ODLModule loader as execution; preserve its CompileReport API
and report actual checked types. Update explicit loader/bundle dependency order
and tests. Lexical, module, typing and resource errors must fail explicitly.

The executable bootstrap also contradicts old source/site assertions that no
VM or instruction output exists. Update current contracts and regenerate their
HTML from source with a reproducible renderer; do not hand-edit generated pages.
Correct the site's stale assertion that NBG elaboration bypasses MKTD2 checking.

Acceptance: facade and runner agree on definitions and universes; malformed
modules fail; full kernel gate already passed at 8d7a534, and a final gate must
cover this follow-up. Generated report provenance and local links must match.
Jech is excluded.


Implementation: facade delegates to ODLModule; dependency lists for the master
loader and both SML bundle exporters include computation inspection and modules.
Slice an passes 14 cases; transparent-let slice al still passes all 12. The
common ascription returns its already checked annotation instead of recursively
rechecking the same value. Current architecture contracts distinguish classical
postulates from executable pure programs. Site rendering has pinned dependency,
source digest/revision metadata and a rendering regression test.

**Done when:** Facade and runner use the same checked module semantics and inferred universes; malformed declarations reject and current docs are reproducibly rendered.
