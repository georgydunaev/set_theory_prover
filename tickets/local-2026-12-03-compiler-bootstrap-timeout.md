# Bound legacy compiler bootstrap and clarify runner timeout guarantees

**State:** open local draft; not submitted to GitLab
**Date:** 2026-12-03
**Priority:** medium

## Evidence

`run_ml_safe()` calls `get_poly_bin()` before recording its start time and before
the subprocess timeout handler. If no compiler is found and the legacy package
directory exists, `_ensure_local_poly()` calls `subprocess.run(["dpkg-deb", ...],
check=True)` for each archive without a timeout. Compiler discovery can therefore
block outside the configured timeout; elapsed time also excludes this setup.
The function docstring's guarantee of termination overstates this behavior.

This is confirmed by code inspection; no hanging extraction was launched. The
legacy package directory is absent in this environment, so this path was not
exercised by the native compiler tests.

## Proposed bounded task

Move legacy installation into an explicit setup command, or give bootstrap a
bounded timeout and report its failures. Clarify whether the CLI timeout bounds
compiler execution only or the entire operation. Audit adjacent subprocess
handling for child-process lifetime guarantees before retaining broad claims.

## Acceptance

A mocked stalled extraction returns a failure within the selected setup policy,
does not publish an executable wrapper, and exposes a useful diagnostic. Tests
must not modify `/botworkspace` or require Debian package installation.
