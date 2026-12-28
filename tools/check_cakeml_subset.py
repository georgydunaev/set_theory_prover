#!/usr/bin/env python3
"""
tools/check_cakeml_subset.py — CakeML Pure Subset Compatibility Linter.
(by AGENTS.md principle 7: SML portable between Poly/ML and CakeML)

Static analyzer inspecting Obelisk pedestal .ML files (`dependent_syntax.ML`,
`dependent_eval.ML`, `verified_theorems.ML`, `proof_expressions.ML`,
`nbg_set_algebra.ML`) for CakeML compatibility:
1. Detects non-CakeML FFI or unsafe constructs (`Unsafe.`, `Foreign.`, `Socket.`,
   `Posix.`, `PolyML.`, `SMLofNJ.`) outside comments while allowing pure Standard ML
   datatypes, functions, structures, and local `ref` budgets.
2. Detects raw non-ASCII bytes (> 0x7F) inside SML string literals.
3. Outputs a structured JSON compatibility report with `--json`.
"""

import glob
import argparse
import json
import os
import re
import sys
from typing import Any, Dict, List, Optional

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")

DEFAULT_PEDESTAL_FILES = [
    "mktd3/pedestal/dependent_syntax.ML",
    "mktd3/pedestal/dependent_substitution.ML",
    "mktd3/pedestal/dependent_reduction.ML",
    "mktd3/pedestal/dependent_definitions.ML",
    "mktd3/pedestal/dependent_eval.ML",
    *sorted(os.path.relpath(f, PROGRAM_DIR) for f in glob.glob(os.path.join(PROGRAM_DIR, "mktd3/library_*.ML"))),
    "mktd3/library/verified_theorems.ML",
    "mktd3/surface/proof_expressions.ML",
    "mktd3/library/nbg_set_algebra.ML",
    "mktd3/library/nbg_functions.ML",
    "mktd3/library/nbg_relational_algebra.ML",
    "mktd3/library/nbg_function_spaces.ML",
    "mktd3/library/nbg_quotients.ML",
    "mktd3/library/nbg_orders.ML",
    "mktd3/surface/proof_expression_tactics.ML",
    "mktd3/library/nbg_regularity.ML",
    "mktd3/library/nbg_power_theorems.ML",
    "mktd3/library/nbg_ordinal_properties.ML",
    "mktd3/library/nbg_choice_theorems.ML",
    "mktd3/library/nbg_limitation_of_size.ML",
    "experiments/lcf.ML",
    "bridge/variant_bridge.ML",
    "experiments/resolution_prover.ML",
    "experiments/tableaux_prover.ML",
    "experiments/tptp_translator.ML",
]

FORBIDDEN_CONSTRUCTS = [
    ("Unsafe.", "Non-CakeML Unsafe structure access"),
    ("Foreign.", "Non-CakeML Foreign FFI access"),
    ("Socket.", "Non-CakeML Socket OS networking access"),
    ("Posix.", "Non-CakeML Posix OS call"),
    ("Unix.", "Non-CakeML Unix OS call"),
    ("Windows.", "Non-CakeML Windows OS call"),
    ("CInterface.", "Non-CakeML CInterface FFI call"),
    ("ML90.", "Legacy ML90 structure access"),
    ("Signals.", "Non-CakeML OS signal handling"),
    ("PolyML.", "Compiler-specific PolyML pragma inside portable pedestal module"),
    ("SMLofNJ.", "Compiler-specific SML/NJ structure access"),
]


def strip_sml_comments(source: str) -> str:
    """Replaces SML nested comments (* ... *) with spaces while preserving newlines."""
    out: List[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_str = False
    while i < n:
        ch = source[i]
        if depth == 0:
            if in_str:
                if ch == "\\" and i + 1 < n:
                    out.append(ch)
                    out.append(source[i + 1])
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                out.append(ch)
                i += 1
                continue
            else:
                if ch == '"':
                    in_str = True
                    out.append(ch)
                    i += 1
                    continue
                if ch == "(" and i + 1 < n and source[i + 1] == "*":
                    depth += 1
                    out.append("  ")
                    i += 2
                    continue
                out.append(ch)
                i += 1
                continue
        else:
            if ch == "(" and i + 1 < n and source[i + 1] == "*":
                depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "*" and i + 1 < n and source[i + 1] == ")":
                depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
    return "".join(out)


def analyze_ml_source(source: str, filename: str = "<memory>") -> Dict[str, Any]:
    """Analyzes SML source string for CakeML pure subset compatibility."""
    clean = strip_sml_comments(source)
    violations: List[Dict[str, Any]] = []

    for lineno, line in enumerate(clean.splitlines(), start=1):
        for prefix, reason in FORBIDDEN_CONSTRUCTS:
            # Check outside string literals by stripping strings for identifier scan
            line_no_strings = re.sub(r'"(?:\\.|[^"\\])*"', '""', line)
            if prefix in line_no_strings:
                violations.append({
                    "file": filename,
                    "line": lineno,
                    "construct": prefix,
                    "reason": reason,
                    "snippet": line.strip(),
                })
        # Check string literals for raw non-ASCII bytes
        for m in re.finditer(r'"(?:\\.|[^"\\])*"', line):
            lit = m.group(0)
            if any(ord(c) > 0x7F for c in lit):
                violations.append({
                    "file": filename,
                    "line": lineno,
                    "construct": "non-ASCII string literal",
                    "reason": "Raw non-ASCII UTF-8 bytes in SML string literal",
                    "snippet": lit,
                })

    datatypes = len(re.findall(r"\bdatatype\b", clean))
    functions = len(re.findall(r"\bfun\b", clean))
    local_refs = len(re.findall(r"\bref\b", clean))

    return {
        "file": filename,
        "compatible": len(violations) == 0,
        "violations": violations,
        "stats": {
            "datatypes": datatypes,
            "functions": functions,
            "local_refs": local_refs,
        },
    }


def analyze_ml_file(filepath: str) -> Dict[str, Any]:
    with open(filepath, "r", encoding="utf-8", errors="replace") as f:
        src = f.read()
    return analyze_ml_source(src, filename=os.path.basename(filepath))


def run_cakeml_linter(files: Optional[List[str]] = None) -> Dict[str, Any]:
    target_files = files or [os.path.join(PROGRAM_DIR, f) for f in DEFAULT_PEDESTAL_FILES]
    results = []
    all_compatible = True
    total_violations = 0
    for fpath in target_files:
        res = analyze_ml_file(fpath)
        results.append(res)
        if not res["compatible"]:
            all_compatible = False
            total_violations += len(res["violations"])
    return {
        "compatible": all_compatible,
        "files_checked": len(results),
        "total_violations": total_violations,
        "results": results,
    }


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="CakeML Pure Subset Compatibility Linter")
    parser.add_argument("files", nargs="*", help="Optional .ML files to inspect")
    parser.add_argument("--json", action="store_true", help="Emit JSON compatibility report")
    args = parser.parse_args(argv)

    report = run_cakeml_linter(args.files if args.files else None)
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        status = "PASS" if report["compatible"] else "FAIL"
        print(f"[{status}] CakeML Subset Compatibility Linter: {report['files_checked']} files checked, {report['total_violations']} violations.")
        for r in report["results"]:
            badge = "OK" if r["compatible"] else "VIOLATION"
            print(f"  - {r['file']}: [{badge}] (datatypes={r['stats']['datatypes']}, funs={r['stats']['functions']}, refs={r['stats']['local_refs']})")
            for v in r["violations"]:
                print(f"      Line {v['line']}: {v['construct']} ({v['reason']})")
    return 0 if report["compatible"] else 1


if __name__ == "__main__":
    sys.exit(main())
