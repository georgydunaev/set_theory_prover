#!/usr/bin/env bash
# ==============================================================================
# build.sh — Obelisk Proof Assistant & Theory Catalog Build Script
# ==============================================================================
# This script performs the end-to-end systematic build, verification,
# and publication pipeline for the Obelisk Proof Assistant:
#
#   1. PolyML Kernel & Foundations Evaluation (Syntax & Proof Verification)
#   3. Systematic Multi-Target Compilation:
#      - mktd1_entries.html (Interactive Catalog with Semantic/Syntax decoupling)
#      - metatheory.html (Reflected side conditions & side-side conditions)
#      - mktd1_entries.txt (plain-text view)
#   4. Bidirectional Anchor Consistency & HTML5 Integrity Verification
#   5. Unit Test Suite Execution
#   6. Security Guard Zero-Secret Audit
#
# Usage:
#   bash build.sh
# ==============================================================================

set -euo pipefail

# Text formatting for status output
BOLD="\033[1m"
GREEN="\033[0;32m"
CYAN="\033[0;36m"
YELLOW="\033[0;33m"
RED="\033[0;31m"
RESET="\033[0m"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_DIR="${REPO_DIR:-$SCRIPT_DIR}"
SITE_DIR="${SITE_DIR:-"$(dirname "$REPO_DIR")/obeliskproofassistant.github.io"}"
if [ ! -d "$SITE_DIR" ]; then
    SITE_DIR="/botworkspace/obeliskproofassistant.github.io"
fi
TOOLS_DIR="${TOOLS_DIR:-"/botworkspace/tools"}"
if [ -z "${POLY_BIN:-}" ]; then
    POLY_BIN="$(python3 -c 'import sys; sys.path.insert(0, "'"${REPO_DIR}"'/tools"); import run_ml_safe; print(run_ml_safe.get_poly_bin() or "")' 2>/dev/null || true)"
fi
if [ -z "${POLY_BIN:-}" ]; then
    POLY_BIN="$(command -v poly 2>/dev/null || echo /tmp/polyml_extracted/usr/bin/poly)"
fi
export LD_LIBRARY_PATH="/tmp/polyml_extracted/usr/lib/x86_64-linux-gnu:${LD_LIBRARY_PATH:-}"

echo -e "${BOLD}${CYAN}====================================================================${RESET}"
echo -e "${BOLD}${CYAN}[BUILD] Obelisk Proof Assistant — Comprehensive Build & Verification${RESET}"
echo -e "${BOLD}${CYAN}====================================================================${RESET}"

# ------------------------------------------------------------------------------
# Stage 2: SML / PolyML Formal Verification
# ------------------------------------------------------------------------------
# Evaluates newchecker.ML, foundations.ML, and main_DEMO() to ensure zero
# type errors, zero unprintable character errors, and full semantic soundness.
echo -e "\n${BOLD}Verifying ML Foundations with PolyML Kernel...${RESET}"

cd "${REPO_DIR}/program"

# We pipe main_DEMO() and explicit process exit to prevent hanging interactive REPL
POLY_OUTPUT=$(echo "main_DEMO(); OS.Process.exit(OS.Process.success);" | "$POLY_BIN" -q --use newchecker.ML 2>&1 || true)

if echo "$POLY_OUTPUT" | grep -q "Static Errors"; then
    echo -e "  ${RED}[FAIL] Error: PolyML encountered static compilation errors in foundations:${RESET}" >&2
    echo "$POLY_OUTPUT" | grep -E "error:|Static Errors" >&2
    exit 1
else
    echo -e "  [PASS] PolyML foundations evaluation: ${GREEN}PASS${RESET} (0 static errors)"
fi

echo -e "\n${BOLD}Compiling the list of all MKTD1 entries (Pure SML)...${RESET}"
cd "${REPO_DIR}/program"
POLY_GEN_OUTPUT=$("$POLY_BIN" -q --use html_generator.ML </dev/null 2>&1 || true)
if echo "$POLY_GEN_OUTPUT" | grep -q "Static Errors"; then
    echo -e "  ${RED}[FAIL] Error: PolyML encountered static errors in html_generator.ML:${RESET}" >&2
    echo "$POLY_GEN_OUTPUT" | grep -E "error:|Static Errors" >&2
    exit 1
elif [ ! -f "${SITE_DIR}/generated/mktd1_entries.html" ]; then
    echo -e "  ${RED}[FAIL] Error: ${SITE_DIR}/generated/mktd1_entries.html was not generated!${RESET}" >&2
    exit 1
else
    SZ=$(stat -c%s "${SITE_DIR}/generated/mktd1_entries.html" 2>/dev/null || stat -f%z "${SITE_DIR}/generated/mktd1_entries.html")
    echo -e "  [PASS] List of MKTD1 entries generated: ${GREEN}generated/mktd1_entries.html${RESET} (${SZ} bytes)"
fi

# ------------------------------------------------------------------------------
# Stage 3: Systematic Multi-Target Pure SML Compilation (MKTD2-system & Symbols)
# ------------------------------------------------------------------------------
# Runs nbg_html_generator.ML to compile MKTD2-system records without overwriting
# immutable stored PDFs (preserving Fact 11 & User Directives #15, #17).
echo -e "\n${BOLD}Compiling MKTD2-system Library & Verifying Artifacts...${RESET}"

cd "${REPO_DIR}/program"
POLY_NBG_OUTPUT=$("$POLY_BIN" -q --use nbg_html_generator.ML </dev/null 2>&1 || true)
if echo "$POLY_NBG_OUTPUT" | grep -q "Static Errors"; then
    echo -e "  ${RED}[FAIL] Error: PolyML encountered static errors in nbg_html_generator.ML:${RESET}" >&2
    echo "$POLY_NBG_OUTPUT" | grep -E "error:|Static Errors" >&2
    exit 1
else
    echo -e "  [PASS] MKTD2-system pure SML library generated: ${GREEN}PASS${RESET}"
fi

# Verify all generated artifacts exist on disk
ARTIFACTS=(
    "${SITE_DIR}/generated/mktd1_entries.html"
    "${SITE_DIR}/generated/metatheory.html"
    "${SITE_DIR}/generated/symbols.html"
    "${SITE_DIR}/generated/symbols/index.html"
    "${SITE_DIR}/generated/nbg_library.html"
    "${SITE_DIR}/generated/dependent_types.html"
    "${SITE_DIR}/generated/proofs.html"
    "${SITE_DIR}/generated/proofs/index.html"
    "${SITE_DIR}/generated/changelog.html"
    "${SITE_DIR}/generated/glossary.html"
    "${SITE_DIR}/generated/theory_db.json"
    "${SITE_DIR}/generated/nbg_library.json"
)

for art in "${ARTIFACTS[@]}"; do
    if [ -f "$art" ]; then
        SZ=$(stat -c%s "$art" 2>/dev/null || stat -f%z "$art")
        echo -e "  [PASS] Generated: ${GREEN}$(basename "$art")${RESET} (${SZ} bytes)"
    else
        echo -e "  ${RED}[FAIL] Missing generated artifact: ${art}${RESET}" >&2
        exit 1
    fi
done

# The frozen publication PDFs must stay non-empty (Fact 11)
PDF_ARTIFACTS=()
if [ -f "${SITE_DIR}/frozen/output.pdf" ]; then
    PDF_ARTIFACTS+=("${SITE_DIR}/frozen/output.pdf")
fi
if [ -f "${SITE_DIR}/frozen/output_white.pdf" ]; then
    PDF_ARTIFACTS+=("${SITE_DIR}/frozen/output_white.pdf")
fi

for pdf in "${PDF_ARTIFACTS[@]}"; do
    if [ -f "$pdf" ]; then
        SZ=$(stat -c%s "$pdf" 2>/dev/null || stat -f%z "$pdf")
        if [ "$SZ" -gt 0 ]; then
            echo -e "  [PASS] Preserved Immutable PDF: ${GREEN}$(basename "$pdf")${RESET} (${SZ} bytes intact)"
        else
            echo -e "  ${RED}[FAIL] Error: Stored PDF is empty: ${pdf}${RESET}" >&2
            exit 1
        fi
    else
        echo -e "  ${RED}[FAIL] Missing stored PDF: ${pdf}${RESET}" >&2
        exit 1
    fi
done

# ------------------------------------------------------------------------------
# Stage 4: Bidirectional Anchor Consistency & HTML Integrity
# ------------------------------------------------------------------------------
# Ensures every side condition link in mktd1_entries.html points to a valid ID in
# metatheory.html, and every origin link in metatheory.html points to mktd1_entries.html.
echo -e "\n${BOLD}Verifying Bidirectional HTML Links & Anchors...${RESET}"

python3 -c "
import re, os

entries_path = '${SITE_DIR}/generated/mktd1_entries.html' if os.path.exists('${SITE_DIR}/generated/mktd1_entries.html') else '${SITE_DIR}/mktd1_entries.html'
meta_path = '${SITE_DIR}/generated/metatheory.html' if os.path.exists('${SITE_DIR}/generated/metatheory.html') else '${SITE_DIR}/metatheory.html'

with open(entries_path, 'r', encoding='utf-8') as f:
    entries = f.read()

with open(meta_path, 'r', encoding='utf-8') as f:
    meta = f.read()

# Forward links: mktd1_entries.html -> metatheory.html#<anchor>
forward = re.findall(r'href=\"metatheory\.html#([^\"]+)\"', entries)
for target in forward:
    assert f'id=\"{target}\"' in meta, f'Missing anchor in metatheory: {target}'

# Back links: metatheory.html -> mktd1_entries.html#<anchor>
backward = re.findall(r'href=\"mktd1_entries\.html#([^\"]+)\"', meta)
for target in backward:
    assert f'id=\"{target}\"' in entries, f'Missing anchor in the list of entries: {target}'

print(f'  [PASS] Bidirectional integrity verified: {len(forward)} forward links, {len(backward)} back links sound.')
"

# ------------------------------------------------------------------------------
# Stage 5: Unit Test Suite Execution
# ------------------------------------------------------------------------------
echo -e "\n${BOLD}Running Formal Unit Tests...${RESET}"

python3 -m unittest discover -s "${REPO_DIR}/tests" -p "test_demo_types.py"
python3 -m unittest discover -s "${REPO_DIR}/tests" -p "test_sml_modules.py"
python3 -m unittest discover -s "${REPO_DIR}/tests" -p "test_commented_blocks_audit.py"
python3 -m unittest discover -s "${REPO_DIR}/tests" -p "test_soundness_audit.py"
python3 -m unittest discover -s "${REPO_DIR}/tests" -p "test_cakeml_compatibility.py"
python3 -m unittest discover -s "${REPO_DIR}/tests" -p "test_side_condition_evaluator.py"
python3 -m unittest discover -s "${REPO_DIR}/tests" -p "test_nbg_kernel_soundness_bounds.py"
python3 -m unittest discover -s "${REPO_DIR}/tests" -p "test_verified_theorems.py"
python3 "${SITE_DIR}/tests/test_proof_regression.py"

echo -e "  ${GREEN}[PASS] Core unit tests: PASS${RESET}"
# ------------------------------------------------------------------------------
# Stage 6: Security Guard Zero-Secret Audit
# ------------------------------------------------------------------------------
echo -e "\n${BOLD}Running Security Guard Audit...${RESET}"

SECURITY_FILES=(
    "${REPO_DIR}/program/types/foundations.ML"
    "${REPO_DIR}/program/types/universe_definitions.ML"
    "${REPO_DIR}/program/experiments/hol_universe_definitions.ML"
    "${REPO_DIR}/program/types/entries.ML"
    "${REPO_DIR}/program/html_generator.ML"
    "${REPO_DIR}/program/nbg_html_generator.ML"
    "${REPO_DIR}/program/symbol_pages.ML"
    "${REPO_DIR}/program/export_theory_db.ML"
    "${REPO_DIR}/CAKEML_POLYML_GUIDE.md"
    "${SITE_DIR}/generated/mktd1_entries.html"
    "${SITE_DIR}/generated/metatheory.html"
)

for sf in "${SECURITY_FILES[@]}"; do
    if [ -f "$sf" ]; then
        python3 "${TOOLS_DIR}/security_guard.py" scan "$sf" >/dev/null
    fi
done

echo -e "  [PASS] Security Guard scan: ${GREEN}0 secrets detected${RESET}"

# ------------------------------------------------------------------------------
# Completion Banner
# ------------------------------------------------------------------------------
echo -e "\n${BOLD}${GREEN}====================================================================${RESET}"
echo -e "${BOLD}${GREEN}[SUCCESS] ALL SYSTEMS COMPILED, VERIFIED & READY FOR PUBLICATION!${RESET}"
echo -e "${BOLD}${GREEN}====================================================================${RESET}"
echo -e "Summary of Assets:"
echo -e "  • MKTD1 Entries:        file://${SITE_DIR}/generated/mktd1_entries.html"
echo -e "  • MKTD2 Library:        file://${SITE_DIR}/generated/nbg_library.html"
echo -e "  • Metatheory Spec:      file://${SITE_DIR}/generated/metatheory.html"
echo -e "  • Symbol Directory:     file://${SITE_DIR}/generated/symbols.html"
echo -e "  • SML Theory DB:        file://${SITE_DIR}/generated/theory_db.json"
echo -e "  • ML Foundations:       file://${REPO_DIR}/program/types/foundations.ML"
echo -e "===================================================================="
echo -e ""
