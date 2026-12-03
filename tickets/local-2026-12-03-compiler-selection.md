# Prefer the selected compiler over the legacy workspace installation

**State:** resolved locally; not submitted to GitLab
**Date:** 2026-12-03
**Scope:** tools/run_ml_safe.py

## Evidence

`get_poly_bin()` checked `/botworkspace/installed/poly` before `shutil.which("poly")`.
When both exist, changing PATH to select an upgraded compiler had no effect on
the Python runner. The shell kernel gate invokes `poly` through PATH, so the two
checks could use different compiler versions.

The regression `test_path_compiler_takes_precedence_over_legacy_installation`
failed before the fix, returning the legacy location instead of the selected one.

## Resolution and acceptance

Prefer PATH while retaining the existing executable checks and fallback order.
Tests cover PATH precedence, absent PATH compiler, and nonexecutable candidates.
Run `python3 -B -m unittest discover -s tests -p test_run_ml_safe.py`.

This is a local maintenance record, not a synchronized tracker issue. The documented
GitLab workspace and its tooling are absent from this checkout.

**Done when:** PATH takes precedence, executable legacy fallback remains available, and nonexecutable candidates reject in runner tests.
