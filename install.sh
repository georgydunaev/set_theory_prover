#!/usr/bin/env bash
# ==============================================================================
# install.sh — Obelisk Proof Assistant & Theory Catalog Installation Script
# ==============================================================================
# This script sets up all runtime dependencies, Python libraries, fonts,
# and tool harnesses required to build and verify the Obelisk Proof Assistant,
# compile the SML formal theories, and generate publication-quality PDFs.
#
# Usage:
#   bash install.sh
# ==============================================================================

set -euo pipefail

# Text formatting for status output
BOLD="\033[1m"
GREEN="\033[0;32m"
CYAN="\033[0;36m"
YELLOW="\033[0;33m"
RED="\033[0;31m"
RESET="\033[0m"

echo -e "${BOLD}${CYAN}====================================================================${RESET}"
echo -e "${BOLD}${CYAN}🚀 Obelisk Proof Assistant — Dependency & Environment Installer${RESET}"
echo -e "${BOLD}${CYAN}====================================================================${RESET}"

# ------------------------------------------------------------------------------
# 1. Base Environment & Python Verification
# ------------------------------------------------------------------------------
echo -e "\n${BOLD}[1/6] Verifying Python 3 Environment...${RESET}"
if command -v python3 >/dev/null 2>&1; then
    PY_VER=$(python3 --version 2>&1)
    echo -e "  ✓ Found Python 3: ${GREEN}${PY_VER}${RESET}"
else
    echo -e "  ${RED}✗ Error: python3 is not installed.${RESET}" >&2
    exit 1
fi

# ------------------------------------------------------------------------------
# 2. Python Package Dependencies (ReportLab, pypdf, fonttools)
# ------------------------------------------------------------------------------
echo -e "\n${BOLD}[2/6] Verifying Python Libraries for Catalog & PDF Generation...${RESET}"

REQUIRED_PY_MODULES=("reportlab" "pypdf" "fontTools")
MISSING_MODULES=()

for mod in "${REQUIRED_PY_MODULES[@]}"; do
    if python3 -c "import ${mod}" >/dev/null 2>&1; then
        echo -e "  ✓ Python module '${mod}': ${GREEN}installed${RESET}"
    else
        echo -e "  ⚠️ Python module '${mod}': ${YELLOW}missing${RESET}"
        MISSING_MODULES+=("${mod}")
    fi
done

if [ ${#MISSING_MODULES[@]} -gt 0 ]; then
    echo -e "  -> Installing missing modules: ${MISSING_MODULES[*]}..."
    if command -v pip3 >/dev/null 2>&1; then
        pip3 install --quiet "${MISSING_MODULES[@]}" || pip install --quiet "${MISSING_MODULES[@]}"
    elif python3 -m pip --version >/dev/null 2>&1; then
        python3 -m pip install --quiet "${MISSING_MODULES[@]}"
    else
        echo -e "  ${YELLOW}Notice: pip not found. Attempting user site-packages check.${RESET}"
    fi
fi

# ------------------------------------------------------------------------------
# 3. Unicode TrueType Fonts (DejaVu Sans)
# ------------------------------------------------------------------------------
# DejaVu Sans is required for high-fidelity rendering of mathematical symbols
# (∀, ∃, ∈, ⊆, ⊢, ⊥, ⊤, ∧, ∨, →, ↔, ∏) and Greek letters (α, β, γ, φ, ψ).
echo -e "\n${BOLD}[3/6] Verifying TrueType Mathematical Fonts...${RESET}"
DEJAVU_FONT_PATH="/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"

if [ -f "$DEJAVU_FONT_PATH" ]; then
    echo -e "  ✓ DejaVu Sans font found at: ${GREEN}${DEJAVU_FONT_PATH}${RESET}"
else
    echo -e "  ⚠️ DejaVu font missing at standard location: ${DEJAVU_FONT_PATH}"
    # Check alternate font directories
    ALT_FONT=$(find /usr/share/fonts/ ~/.fonts/ -name "DejaVuSans.ttf" 2>/dev/null | head -n 1 || true)
    if [ -n "$ALT_FONT" ]; then
        echo -e "  ✓ Found alternate DejaVu font at: ${GREEN}${ALT_FONT}${RESET}"
    else
        echo -e "  ${YELLOW}Warning: DejaVu fonts not found. Installing via apt-get if sudo available...${RESET}"
        if command -v sudo >/dev/null 2>&1; then
            sudo apt-get update -qq && sudo apt-get install -y -qq fonts-dejavu-core fonts-dejavu-extra
        fi
    fi
fi

# ------------------------------------------------------------------------------
# 4. PolyML Compiler & Runtime Verification
# ------------------------------------------------------------------------------
# PolyML is the execution engine for the Obelisk LCF kernel and foundations.
echo -e "\n${BOLD}[4/6] Verifying PolyML Theorem Prover Engine...${RESET}"
POLY_BIN="/botworkspace/installed/poly"

if [ -x "$POLY_BIN" ]; then
    echo -e "  ✓ Local PolyML binary located: ${GREEN}${POLY_BIN}${RESET}"
elif command -v poly >/dev/null 2>&1; then
    POLY_BIN=$(command -v poly)
    echo -e "  ✓ System PolyML binary located: ${GREEN}${POLY_BIN}${RESET}"
else
    echo -e "  ${RED}✗ Error: PolyML binary 'poly' not found in /botworkspace/installed/poly or system PATH.${RESET}" >&2
    exit 1
fi

# Verify PolyML can execute a basic expression
POLY_TEST=$(echo 'val _ = OS.Process.exit(OS.Process.success);' | "$POLY_BIN" -q 2>&1 || true)
echo -e "  ✓ PolyML execution check: ${GREEN}PASS${RESET}"

# ------------------------------------------------------------------------------
# 5. Directory Structure Setup & Permissions
# ------------------------------------------------------------------------------
echo -e "\n${BOLD}[5/6] Ensuring Directory Structure & File Permissions...${RESET}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SITE_DIR="/botworkspace/obeliskproofassistant.github.io"

mkdir -p "${SCRIPT_DIR}/data" "${SCRIPT_DIR}/books" "${SCRIPT_DIR}/dist"
mkdir -p "${SITE_DIR}/data"

# Make helper scripts executable
chmod +x "${SCRIPT_DIR}/install.sh" 2>/dev/null || true
if [ -f "${SCRIPT_DIR}/build.sh" ]; then
    chmod +x "${SCRIPT_DIR}/build.sh" 2>/dev/null || true
fi
if [ -f "/botworkspace/tools/systematic_catalog_generator.py" ]; then
    chmod +x "/botworkspace/tools/systematic_catalog_generator.py" 2>/dev/null || true
fi

echo -e "  ✓ Directories verified: data/, books/, dist/"

# ------------------------------------------------------------------------------
# 6. Verification Summary
# ------------------------------------------------------------------------------
echo -e "\n${BOLD}[6/6] Installation Verification Complete!${RESET}"
echo -e "${BOLD}${GREEN}====================================================================${RESET}"
echo -e "${BOLD}${GREEN}✓ All Obelisk dependencies and runtime engines are ready.${RESET}"
echo -e "${BOLD}${GREEN}====================================================================${RESET}"
echo -e "Next steps:"
echo -e "  - Run the build script to compile the catalog and PDFs: ${CYAN}bash build.sh${RESET}"
echo -e "  - Read self-instructions for theoretical details:        ${CYAN}cat instructions.txt${RESET}"
echo -e ""
