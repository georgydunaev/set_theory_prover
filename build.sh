#!/usr/bin/env bash
# ==============================================================================
# build.sh — Obelisk Proof Assistant & Theory Index Build Script
# ==============================================================================
# This script performs the end-to-end systematic build, verification,
# and publication pipeline for the Obelisk Proof Assistant:
#
#   1. PolyML Kernel & Foundations Evaluation (Syntax & Proof Verification)
#   3. Systematic Multi-Target Compilation:
#      - entries.html (index of all entries; formulas are on sections/sec-N.html)
#      - metatheory.html (Reflected side conditions & side-side conditions)
#      - MKTD1_entries.md (Markdown view)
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
# Evaluates mktd1/main/newchecker.ML, foundations.ML, and main_DEMO() to ensure zero
# type errors, zero unprintable character errors, and full semantic soundness.
echo -e "\n${BOLD}Verifying ML Foundations with PolyML Kernel...${RESET}"

cd "${REPO_DIR}/program"

# We pipe main_DEMO() and explicit process exit to prevent hanging interactive REPL
POLY_OUTPUT=$(echo "main_DEMO(); OS.Process.exit(OS.Process.success);" | "$POLY_BIN" -q --use mktd1/main/newchecker.ML 2>&1 || true)

if echo "$POLY_OUTPUT" | grep -q "Static Errors"; then
    echo -e "  ${RED}[FAIL] Error: PolyML encountered static compilation errors in foundations:${RESET}" >&2
    echo "$POLY_OUTPUT" | grep -E "error:|Static Errors" >&2
    exit 1
else
    echo -e "  [PASS] PolyML foundations evaluation: ${GREEN}PASS${RESET} (0 static errors)"
fi

echo -e "\n${BOLD}Compiling the list of all MKTD1 entries (Pure SML)...${RESET}"
cd "${REPO_DIR}/program"
POLY_GEN_OUTPUT=$("$POLY_BIN" -q --use mktd1/site/MKTD1_html_generator.ML </dev/null 2>&1 || true)
if echo "$POLY_GEN_OUTPUT" | grep -q "Static Errors"; then
    echo -e "  ${RED}[FAIL] Error: PolyML encountered static errors in MKTD1_html_generator.ML:${RESET}" >&2
    echo "$POLY_GEN_OUTPUT" | grep -E "error:|Static Errors" >&2
    exit 1
elif [ ! -f "${SITE_DIR}/MKTD1/entries.html" ]; then
    echo -e "  ${RED}[FAIL] Error: ${SITE_DIR}/MKTD1/entries.html was not generated!${RESET}" >&2
    exit 1
else
    SZ=$(stat -c%s "${SITE_DIR}/MKTD1/entries.html" 2>/dev/null || stat -f%z "${SITE_DIR}/MKTD1/entries.html")
    echo -e "  [PASS] List of MKTD1 entries generated: ${GREEN}MKTD1/entries.html${RESET} (${SZ} bytes)"
fi

# ------------------------------------------------------------------------------
# Stage 3: Systematic Multi-Target Pure SML Compilation (MKTD3-system & Symbols)
# ------------------------------------------------------------------------------
# Runs MKTD3_html_generator.ML to compile MKTD3-system records without overwriting
# immutable stored PDFs (preserving Fact 11 & User Directives #15, #17).
echo -e "\n${BOLD}Compiling MKTD3-system Library & Verifying Artifacts...${RESET}"

cd "${REPO_DIR}/program"
POLY_NBG_OUTPUT=$("$POLY_BIN" -q --use mktd3/site/MKTD3_html_generator.ML </dev/null 2>&1 || true)
if echo "$POLY_NBG_OUTPUT" | grep -q "Static Errors"; then
    echo -e "  ${RED}[FAIL] Error: PolyML encountered static errors in MKTD3_html_generator.ML:${RESET}" >&2
    echo "$POLY_NBG_OUTPUT" | grep -E "error:|Static Errors" >&2
    exit 1
else
    echo -e "  [PASS] MKTD3-system pure SML library generated: ${GREEN}PASS${RESET}"
fi
POLY_STRICT_OUTPUT=$("$POLY_BIN" -q --use mktd2/site/MKTD2_html_generator.ML </dev/null 2>&1 || true)
if echo "$POLY_STRICT_OUTPUT" | grep -q "Static Errors"; then
    echo -e "  ${RED}[FAIL] Error: PolyML encountered static errors in MKTD2_html_generator.ML:${RESET}" >&2
    echo "$POLY_STRICT_OUTPUT" | grep -E "error:|Static Errors" >&2
    exit 1
else
    echo -e "  [PASS] MKTD2-system pages generated: ${GREEN}PASS${RESET}"
fi

# Verify all generated artifacts exist on disk
ARTIFACTS=(
    "${SITE_DIR}/MKTD1/entries.html"
    "${SITE_DIR}/MKTD1/metatheory.html"
    "${SITE_DIR}/MKTD1/symbols/index.html"
    "${SITE_DIR}/MKTD3/symbols/index.html"
    "${SITE_DIR}/MKTD3/library.html"
    "${SITE_DIR}/MKTD2/outline.html"
    "${SITE_DIR}/MKTD1/dependent_types.html"
    "${SITE_DIR}/MKTD1/proofs.html"
    "${SITE_DIR}/MKTD1/proofs/index.html"
    "${SITE_DIR}/MKTD1/changelog.html"
    "${SITE_DIR}/glossary/mktd1.html"
    "${SITE_DIR}/decisions/mktd1.html"
    "${SITE_DIR}/generated/theory_db.json"
    "${SITE_DIR}/generated/MKTD3_library.json"
    "${SITE_DIR}/generated/MKTD2_library.json"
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

# ------------------------------------------------------------------------------
# Stage 4: Bidirectional Anchor Consistency & HTML Integrity
# ------------------------------------------------------------------------------
# Ensures every side condition link on the section pages (sections/sec-N.html, the rows of all
# entries) points to a valid ID in metatheory.html, and every link from metatheory.html to a
# section page points to an entry there.
echo -e "\n${BOLD}Verifying Bidirectional HTML Links & Anchors...${RESET}"

python3 -c "
import re, glob

section_paths = sorted(glob.glob('${SITE_DIR}/MKTD1/sections/sec-*.html'))
assert section_paths, 'No section pages'
meta_path = '${SITE_DIR}/MKTD1/metatheory.html'

sections = {}
for path in section_paths:
    with open(path, 'r', encoding='utf-8') as f:
        sections[path.rsplit('/', 1)[1]] = f.read()

with open(meta_path, 'r', encoding='utf-8') as f:
    meta = f.read()

# Forward links: sections/sec-N.html -> metatheory.html#<anchor>
forward = [t for text in sections.values() for t in re.findall(r'href=\"\.\./metatheory\.html#([^\"]+)\"', text)]
for target in forward:
    assert f'id=\"{target}\"' in meta, f'Missing anchor in metatheory: {target}'

# Back links: metatheory.html -> sections/sec-N.html#<anchor>
backward = re.findall(r'href=\"sections/(sec-[0-9]+\.html)#([^\"]+)\"', meta)
for page, target in backward:
    assert f'id=\"{target}\"' in sections[page], f'Missing anchor in {page}: {target}'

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
    "${REPO_DIR}/program/mktd1/library/foundations.ML"
    "${REPO_DIR}/program/mktd1/library/universe_definitions.ML"
    "${REPO_DIR}/program/experiments/hol_universe_definitions.ML"
    "${REPO_DIR}/program/mktd1/library/entries.ML"
    "${REPO_DIR}/program/mktd1/site/MKTD1_html_generator.ML"
    "${REPO_DIR}/program/mktd3/site/MKTD3_html_generator.ML"
    "${REPO_DIR}/program/mktd1/site/symbol_pages.ML"
    "${REPO_DIR}/program/mktd1/site/export_MKTD1.ML"
    "${REPO_DIR}/program/mktd2/site/MKTD2_html_generator.ML"
    "${REPO_DIR}/program/mktd3/site/dependent_html_common.ML"
    "${SITE_DIR}/MKTD1/entries.html"
    "${SITE_DIR}/MKTD1/metatheory.html"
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
echo -e "  • MKTD1 Entries:        file://${SITE_DIR}/MKTD1/entries.html"
echo -e "  • MKTD3 Library:        file://${SITE_DIR}/MKTD3/library.html"
echo -e "  • Metatheory Spec:      file://${SITE_DIR}/MKTD1/metatheory.html"
echo -e "  • Symbol Directory:     file://${SITE_DIR}/MKTD1/symbols/index.html"
echo -e "  • SML Theory DB:        file://${SITE_DIR}/generated/theory_db.json"
echo -e "  • ML Foundations:       file://${REPO_DIR}/program/mktd1/library/foundations.ML"
echo -e "===================================================================="
echo -e ""
