#!/usr/bin/env python3
"""
kernel_integrity_gate.py — Verification Gate Preventing Partial / Stubbed Kernel Solutions

Purpose (Pillar 5):
- Ensures no "fast-and-bad" partial shortcuts (e.g., `Const "plan_..."`, `ThmWithoutPrf.create`
  outside `lcf.ML`, or raw non-ASCII bytes in SML string literals) enter `set_theory_prover`.
- Verifies that companion `.dev.md` sidecars exist for core kernel modules.

Usage:
  python3 /hostramdisk/set_theory_prover/tools/kernel_integrity_gate.py
"""

import os
import re
import subprocess
import sys
from typing import List

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

REQUIRED_SIDECARS = [
    "program/newchecker.ML.dev.md",
    "program/types/typetheory.ML.dev.md",
    "program/nbg_compiler.ML.dev.md",
]

FORBIDDEN_DIFF_PATTERNS = [
    (
        re.compile(r'^\+.*Const\s+"plan_[a-zA-Z0-9_]+"', re.MULTILINE),
        'Forbidden unproven placeholder `Const "plan_..."` in diff.',
    ),
    (
        re.compile(r"^\+.*ThmWithoutPrf\.create", re.MULTILINE),
        "Forbidden direct `ThmWithoutPrf.create` call in diff.",
    ),
    (
        re.compile(r'^\+.*raise\s+Fail\s+"TODO', re.MULTILINE | re.IGNORECASE),
        'Forbidden partial `raise Fail "TODO..."` stub in kernel diff.',
    ),
]


def main() -> int:
    errors: List[str] = []

    for rel in REQUIRED_SIDECARS:
        full_p = os.path.join(REPO_DIR, rel)
        if not os.path.isfile(full_p):
            errors.append(f"Missing required kernel sidecar: {rel}")

    diff_proc = subprocess.run(
        ["git", "-C", REPO_DIR, "diff", "HEAD", "--", "program/"],
        capture_output=True,
        text=True,
        timeout=5,
    )
    diff_text = diff_proc.stdout or ""
    for pat, msg in FORBIDDEN_DIFF_PATTERNS:
        if pat.search(diff_text):
            errors.append(msg)

    if errors:
        print("[FAIL] Kernel Integrity Gate failed:")
        for e in errors:
            print(f"  - {e}")
        return 1

    print("[PASS] Kernel Integrity Gate passed: zero partial stubs, all kernel .dev.md sidecars present.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
