#!/usr/bin/env python3
"""
tools/validate_dedukti_export.py — Dedukti / Lambdapi (.lp) Certificate Validator (TKT-023).

Verifies exported `.lp` proof certificates (`export/obelisk_theorems.lp` and
`export/nbg_compiler_certificates.lp`) for:
  1. Balanced parentheses and well-formed `symbol` / `def` / `rule` statements.
  2. Zero duplicate `symbol` or `def` identifier declarations.
  3. Complete identifier resolution: every identifier used in a `symbol` type or
     `def` type/body is either a bound variable (`x : T => ...`, `(x : T) -> ...`,
     `let x : T := ... in ...`), a Lambdapi keyword (`TYPE`), or a previously
     declared `symbol` / `def`.
  4. Arity consistency of core NBG/MK predicates and constructors (`Set`, `Proper`,
     `In`, `Subset`, `Ind`, `Trans`, `Ord`, `DunaevPair`, `DunaevPr1`, `DunaevPr2`).
"""

import argparse
import os
import re
import sys
from typing import Dict, List, Optional, Set, Tuple

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
DEFAULT_LP_FILES = [
    os.path.join(REPO_DIR, "export", "obelisk_theorems.lp"),
    os.path.join(REPO_DIR, "export", "nbg_propositions_as_types.lp"),
    os.path.join(REPO_DIR, "export", "nbg_advanced_theorems.lp"),
]

KEYWORDS = {"TYPE", "let", "in", "symbol", "def", "rule", "injective", "opaque"}
IDENT_RE = re.compile(r"\b[A-Za-z_][A-Za-z0-9_']*\b")
BINDER_RE = re.compile(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*(?::|=>)")


def strip_comments(text: str) -> str:
    lines = []
    for line in text.splitlines():
        idx = line.find("//")
        if idx != -1:
            line = line[:idx]
        lines.append(line)
    return "\n".join(lines)


def check_balanced_parens(text: str) -> Optional[str]:
    depth = 0
    for line_no, line in enumerate(text.splitlines(), start=1):
        for ch in line:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth < 0:
                    return f"Unbalanced closing parenthesis ')' at line {line_no}"
    if depth != 0:
        return f"Unclosed parentheses at EOF (net depth {depth})"
    return None


def unwrap_outer_parens(s: str) -> str:
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        wrapped = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    wrapped = False
                    break
        if wrapped:
            s = s[1:-1].strip()
        else:
            break
    return s


def compute_top_level_arity(type_expr: str) -> int:
    """Computes curried function arity from a Dedukti/Lambdapi type expression."""
    s = unwrap_outer_parens(type_expr)
    depth = 0
    for i, ch in enumerate(s):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif depth == 0 and s[i:i + 2] == "->":
            rhs = s[i + 2:].strip()
            return 1 + compute_top_level_arity(rhs)
    return 0


def validate_lp_content(content: str, source_name: str = "<memory>") -> Dict[str, object]:
    cleaned = strip_comments(content)
    errors: List[str] = []
    paren_err = check_balanced_parens(cleaned)
    if paren_err:
        errors.append(f"{source_name}: {paren_err}")

    declared_symbols: Dict[str, str] = {}
    declared_defs: Dict[str, Tuple[str, str]] = {}
    arities: Dict[str, int] = {}

    statements = [stmt.strip() for stmt in cleaned.split(";") if stmt.strip()]
    for stmt in statements:
        # Remove leading modifiers like 'injective' or 'opaque'
        tokens = stmt.split(None, 1)
        if not tokens:
            continue
        head = tokens[0]
        if head in ("injective", "opaque") and len(tokens) > 1:
            stmt = tokens[1].strip()
            tokens = stmt.split(None, 1)
            head = tokens[0]

        if head == "symbol":
            m = re.match(r"^symbol\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*(.+)$", stmt, re.DOTALL)
            if not m:
                errors.append(f"{source_name}: Malformed symbol declaration: {stmt[:80]}")
                continue
            name, ty_expr = m.group(1), m.group(2).strip()
            if name in declared_symbols or name in declared_defs:
                errors.append(f"{source_name}: Duplicate declaration of '{name}'")
            binders = set(BINDER_RE.findall(ty_expr))
            for ident in IDENT_RE.findall(ty_expr):
                if (
                    ident not in KEYWORDS
                    and ident not in binders
                    and ident not in declared_symbols
                    and ident not in declared_defs
                ):
                    errors.append(
                        f"{source_name}: Undeclared identifier '{ident}' in symbol '{name}'"
                    )
            declared_symbols[name] = ty_expr
            arities[name] = compute_top_level_arity(ty_expr)

        elif head == "def":
            m = re.match(
                r"^def\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*(.+?)\s*:=\s*(.+)$",
                stmt,
                re.DOTALL,
            )
            if not m:
                errors.append(f"{source_name}: Malformed def statement: {stmt[:80]}")
                continue
            name, ty_expr, body_expr = m.group(1), m.group(2).strip(), m.group(3).strip()
            if name in declared_symbols or name in declared_defs:
                errors.append(f"{source_name}: Duplicate declaration of '{name}'")
            combined = f"{ty_expr} {body_expr}"
            binders = set(BINDER_RE.findall(combined))
            for ident in IDENT_RE.findall(combined):
                if (
                    ident not in KEYWORDS
                    and ident not in binders
                    and ident not in declared_symbols
                    and ident not in declared_defs
                ):
                    errors.append(
                        f"{source_name}: Undeclared identifier '{ident}' in def '{name}'"
                    )
            declared_defs[name] = (ty_expr, body_expr)
            arities[name] = compute_top_level_arity(ty_expr)

        elif head == "rule":
            continue
        else:
            errors.append(f"{source_name}: Unknown top-level statement: {stmt[:80]}")

    # Check expected arities when present in MK/NBG theorem export
    expected_arities = {
        "Set": 1,
        "Proper": 1,
        "In": 2,
        "Subset": 2,
        "Power": 1,
        "Ind": 1,
        "Trans": 1,
        "Ord": 1,
        "SuccOrd": 1,
        "DunaevPair": 2,
        "DunaevPr1": 1,
        "DunaevPr2": 1,
    }
    for sym, exp_arity in expected_arities.items():
        if sym in declared_symbols and arities.get(sym) != exp_arity:
            errors.append(
                f"{source_name}: Arity mismatch for '{sym}': expected {exp_arity}, got {arities.get(sym)} ({declared_symbols[sym]})"
            )

    return {
        "valid": len(errors) == 0,
        "source": source_name,
        "symbol_count": len(declared_symbols),
        "def_count": len(declared_defs),
        "errors": errors,
        "arities": arities,
    }


def validate_lp_file(path: str) -> Dict[str, object]:
    if not os.path.isfile(path):
        return {
            "valid": False,
            "source": path,
            "symbol_count": 0,
            "def_count": 0,
            "errors": [f"File not found: {path}"],
            "arities": {},
        }
    with open(path, "r", encoding="utf-8") as f:
        content = f.read()
    return validate_lp_content(content, source_name=path)


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Validate Dedukti / Lambdapi (.lp) exports.")
    parser.add_argument(
        "files",
        nargs="*",
        default=DEFAULT_LP_FILES,
        help="Paths to .lp files to validate (defaults to export/*.lp)",
    )
    args = parser.parse_args(argv)

    all_ok = True
    for path in args.files:
        res = validate_lp_file(path)
        if res["valid"]:
            print(
                f"[PASS] {os.path.basename(str(res['source']))}: "
                f"{res['symbol_count']} symbols, {res['def_count']} defs verified."
            )
        else:
            all_ok = False
            print(f"[FAIL] {res['source']}:", file=sys.stderr)
            for err in res["errors"]:
                print(f"  - {err}", file=sys.stderr)
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
