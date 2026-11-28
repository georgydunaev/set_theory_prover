#!/usr/bin/env python3
"""
Theorem Namespace & Duplicate Identifier Linter (TKT-021)
=========================================================
Scans .ML files under program/ (or specified paths) for top-level val/theorem
bindings, detects duplicate bindings within the same structure/file and
collisions with SML Standard Basis Library constructor names, and writes a
structured JSON report to dist/theorem_lint_report.json.
"""

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_PROGRAM_DIR = REPO_ROOT / "program"
DEFAULT_REPORT_PATH = REPO_ROOT / "dist" / "theorem_lint_report.json"

# Standard ML Basis Library constructors that must never be shadowed by val bindings
SML_STD_CONSTRUCTORS = frozenset({
    "NONE",
    "SOME",
    "LESS",
    "EQUAL",
    "GREATER",
    "nil",
    "true",
    "false",
    "ref",
    "Fail",
    "Bind",
    "Match",
    "Subscript",
    "Size",
    "Overflow",
    "Domain",
    "Div",
    "Chr",
    "Empty",
    "Option",
})

STRUCT_RE = re.compile(r"^\s*structure\s+([A-Za-z0-9_']+)\s*(?::>?\s*[A-Za-z0-9_']+\s*)?=")
SIG_RE = re.compile(r"^\s*signature\s+([A-Za-z0-9_']+)\s*=")
VAL_BINDING_RE = re.compile(r"^(\s*)val\s+(?:rec\s+)?([A-Za-z_][A-Za-z0-9_']*)\s*(?::[^=]+)?=")


def strip_sml_comments_preserve_lines(source: str) -> List[str]:
    """Strip (* ... *) nested comments and string literals while preserving line numbers."""
    result: List[str] = []
    depth = 0
    in_string = False
    i = 0
    n = len(source)
    current_line: List[str] = []

    while i < n:
        ch = source[i]
        if ch == "\n":
            result.append("".join(current_line))
            current_line = []
            i += 1
            continue

        if depth == 0:
            if in_string:
                if ch == "\\" and i + 1 < n:
                    i += 2
                    continue
                if ch == '"':
                    in_string = False
                i += 1
                continue
            else:
                if ch == '"':
                    in_string = True
                    current_line.append('""')
                    i += 1
                    continue
                if ch == "(" and i + 1 < n and source[i + 1] == "*":
                    depth = 1
                    i += 2
                    continue
                current_line.append(ch)
                i += 1
        else:
            if ch == "(" and i + 1 < n and source[i + 1] == "*":
                depth += 1
                i += 2
            elif ch == "*" and i + 1 < n and source[i + 1] == ")":
                depth -= 1
                i += 2
            else:
                i += 1

    if current_line or not result:
        result.append("".join(current_line))
    return result


def scan_ml_source(source: str, rel_path: str) -> Dict[str, object]:
    """Scan a single SML source string for top-level val/theorem bindings and collisions."""
    lines = strip_sml_comments_preserve_lines(source)
    current_structure = "<top-level>"
    in_let_depth = 0
    in_sig = False

    bindings: List[Dict[str, object]] = []
    seen_in_scope: Dict[Tuple[str, str], int] = {}
    duplicates: List[Dict[str, object]] = []
    constructor_collisions: List[Dict[str, object]] = []

    for lineno, line in enumerate(lines, start=1):
        sig_match = SIG_RE.match(line)
        if sig_match:
            in_sig = True

        struct_match = STRUCT_RE.match(line)
        if struct_match:
            current_structure = struct_match.group(1)
            in_sig = False

        # Track let ... in ... end depth approximately by indentation + token counts
        tokens = re.findall(r"\b(?:let|local|struct|sig|end)\b", line)
        for tok in tokens:
            if tok in ("let", "local"):
                in_let_depth += 1
            elif tok == "end":
                if in_let_depth > 0:
                    in_let_depth -= 1
                elif in_sig:
                    in_sig = False
                elif current_structure != "<top-level>":
                    current_structure = "<top-level>"

        if in_sig or in_let_depth > 0:
            continue

        val_match = VAL_BINDING_RE.match(line)
        if not val_match:
            continue

        indent = len(val_match.group(1).expandtabs(2))
        name = val_match.group(2)
        # Ignore wildcard `val _ = ...` and deeply nested local bindings (indent > 2)
        if name == "_" or indent > 2:
            continue

        is_theorem = (
            name.startswith("proof")
            or name.startswith("thm")
            or name.endswith("Thm")
            or name.endswith("Theorem")
            or "Proof" in name
        )

        entry = {
            "file": rel_path,
            "structure": current_structure,
            "name": name,
            "line": lineno,
            "is_theorem": is_theorem,
        }
        bindings.append(entry)

        if name in SML_STD_CONSTRUCTORS:
            constructor_collisions.append({
                "file": rel_path,
                "structure": current_structure,
                "name": name,
                "line": lineno,
                "reason": f"Identifier '{name}' collides with SML Standard Basis constructor",
            })

        # Flag duplicate theorem bindings or duplicate module-level bindings inside a structure
        if current_structure != "<top-level>" or is_theorem:
            scope_key = (current_structure, name)
            if scope_key in seen_in_scope:
                duplicates.append({
                    "file": rel_path,
                    "structure": current_structure,
                    "name": name,
                    "line": lineno,
                    "first_line": seen_in_scope[scope_key],
                    "reason": (
                        f"Duplicate top-level val binding '{name}' in structure "
                        f"'{current_structure}' (first defined at line {seen_in_scope[scope_key]})"
                    ),
                })
            else:
                seen_in_scope[scope_key] = lineno

    return {
        "file": rel_path,
        "bindings": bindings,
        "duplicates": duplicates,
        "constructor_collisions": constructor_collisions,
    }


def lint_directory(
    program_dir: Path = DEFAULT_PROGRAM_DIR,
    output_path: Optional[Path] = DEFAULT_REPORT_PATH,
) -> Dict[str, object]:
    """Lint all active .ML files under program_dir and optionally write the JSON report."""
    ml_files = sorted(
        p for p in program_dir.rglob("*.ML") if "DEPRECATED" not in p.parts
    )
    all_bindings: List[Dict[str, object]] = []
    all_duplicates: List[Dict[str, object]] = []
    all_collisions: List[Dict[str, object]] = []

    for ml_file in ml_files:
        try:
            rel_path = str(ml_file.relative_to(REPO_ROOT))
        except ValueError:
            rel_path = str(ml_file)
        source = ml_file.read_text(encoding="utf-8", errors="replace")
        res = scan_ml_source(source, rel_path)
        all_bindings.extend(res["bindings"])
        all_duplicates.extend(res["duplicates"])
        all_collisions.extend(res["constructor_collisions"])

    theorem_bindings = [b for b in all_bindings if b["is_theorem"]]
    report = {
        "scanned_files": len(ml_files),
        "total_top_level_bindings": len(all_bindings),
        "total_theorem_bindings": len(theorem_bindings),
        "duplicate_count": len(all_duplicates),
        "constructor_collision_count": len(all_collisions),
        "passed": len(all_duplicates) == 0 and len(all_collisions) == 0,
        "duplicates": all_duplicates,
        "constructor_collisions": all_collisions,
        "theorems": theorem_bindings,
    }

    if output_path is not None:
        output_path.parent.mkdir(parents=True, exist_ok=True)
        output_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    return report


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Lint SML theorem and top-level val names.")
    parser.add_argument(
        "--dir",
        type=Path,
        default=DEFAULT_PROGRAM_DIR,
        help="Directory of .ML files to scan (default: program/)",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=DEFAULT_REPORT_PATH,
        help="Path to write JSON lint report (default: dist/theorem_lint_report.json)",
    )
    args = parser.parse_args(argv)

    report = lint_directory(program_dir=args.dir, output_path=args.output)
    if not report["passed"]:
        for item in report["constructor_collisions"]:
            print(f"[COLLISION] {item['file']}:{item['line']} - {item['reason']}", file=sys.stderr)
        for item in report["duplicates"]:
            print(f"[DUPLICATE] {item['file']}:{item['line']} - {item['reason']}", file=sys.stderr)
        return 1

    print(
        f"[OK] Scanned {report['scanned_files']} .ML files: "
        f"{report['total_theorem_bindings']} theorem bindings, "
        f"{report['total_top_level_bindings']} top-level val bindings, "
        f"0 collisions, 0 duplicates."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
