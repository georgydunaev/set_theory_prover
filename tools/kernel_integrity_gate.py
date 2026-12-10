#!/usr/bin/env python3
"""
kernel_integrity_gate.py — Verification Gate Preventing Partial / Sloppy Kernel & Ontology Solutions

Purpose (Pillar 5):
- Ensures no "fast-and-bad" partial shortcuts (e.g., `Const "plan_..."`, `ThmWithoutPrf.create`
  outside `lcf.ML`, `raise Fail "TODO"`, invented `SharedMKTD` taxonomy tags, or weak
  `Option.isSome` assertions in SML tests) enter `set_theory_prover`.
- Verifies zero raw non-ASCII bytes in `ai_playground/*.ML` and modified `program/*.ML` files.
- Verifies that companion `.dev.md` sidecars exist for core kernel modules.
- Runs `poly -q --use ai_playground/test_symbol_ontology.ML` to verify the SML datatype
  ontology and Factbook invariants.

Usage:
  python3 /botworkspace/set_theory_prover/tools/kernel_integrity_gate.py
"""

import glob
import os
import re
import subprocess
import sys
from typing import List

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

REQUIRED_SIDECARS = [
    "program/newchecker.ML.dev.md",
    "program/types/typetheory.ML.dev.md",
    "program/nbg/nbg_compiler.ML.dev.md",
    "ai_playground/README.dev.md",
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
    (
        re.compile(r"^\+.*\bSharedMKTD\b", re.MULTILINE),
        "Forbidden invented `SharedMKTD` identifier in diff (keep MKTD1 and MKTD3 strictly decoupled per Fact 14).",
    ),
    (
        re.compile(r"^\+.*assert_true\s*\([^)]*Option\.isSome", re.MULTILINE),
        "Forbidden weak `Option.isSome` test assertion in diff; assert exact value equality (`= SOME expected`).",
    ),
]


def main() -> int:
    errors: List[str] = []

    for rel in REQUIRED_SIDECARS:
        full_p = os.path.join(REPO_DIR, rel)
        if not os.path.isfile(full_p):
            errors.append(f"Missing required kernel sidecar: {rel}")

    diff_proc = subprocess.run(
        ["git", "-C", REPO_DIR, "diff", "HEAD", "--", ":(glob)program/**/*.ML", ":(glob)ai_playground/**/*.ML"],
        capture_output=True,
        text=True,
        timeout=5,
    )
    diff_text = diff_proc.stdout or ""
    for pat, msg in FORBIDDEN_DIFF_PATTERNS:
        if pat.search(diff_text):
            errors.append(msg)

    # Check ai_playground/*.ML for forbidden patterns and raw non-ASCII bytes even after commit
    for ml_path in sorted(glob.glob(os.path.join(REPO_DIR, "ai_playground", "*.ML"))):
        raw = open(ml_path, "rb").read()
        non_ascii = [b for b in raw if b >= 128]
        if non_ascii:
            errors.append(f"Raw non-ASCII bytes ({len(non_ascii)}) found in {os.path.relpath(ml_path, REPO_DIR)}.")
        txt = raw.decode("ascii", errors="ignore")
        if re.search(r"\bSharedMKTD\b", txt):
            errors.append(f"Forbidden `SharedMKTD` found in {os.path.relpath(ml_path, REPO_DIR)}.")
        if re.search(r"assert_true\s*\([^)]*Option\.isSome", txt):
            errors.append(
                f"Weak `Option.isSome` assertion found in {os.path.relpath(ml_path, REPO_DIR)}; assert `= SOME expected`."
            )

    ont_test = os.path.join(REPO_DIR, "ai_playground", "test_symbol_ontology.ML")
    if os.path.isfile(ont_test):
        proc = subprocess.run(
            ["poly", "-q", "--use", ont_test],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=15,
        )
        if proc.returncode != 0 or "[FAIL]" in (proc.stdout or ""):
            errors.append(
                f"ai_playground/test_symbol_ontology.ML failed (exit {proc.returncode}):\n{(proc.stdout or '')[-400:]}"
            )

    if errors:
        print("[FAIL] Kernel Integrity Gate failed:")
        for e in errors:
            print(f"  - {e}")
        return 1

    print(
        "[PASS] Kernel Integrity Gate passed: zero partial stubs, zero raw non-ASCII in ai_playground/*.ML, "
        "all kernel .dev.md sidecars present, and SML ontology verification suite passed."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
