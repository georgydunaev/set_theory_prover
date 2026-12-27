#!/usr/bin/env bash
# =============================================================================
# set_theory_prover/scripts/run_polyc_slice_tests.sh
# Standalone polyc Test Runner for the slices of the MKTD1A pedestal (Issue #61)
#
# Compiles ephemeral test binaries into a temporary directory under /tmp
# (never committing compiled binaries to git per Fact 11), executes them
# deterministically without interactive REPL hangs, and cleans up on exit.
# =============================================================================
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
PROGRAM_DIR="${REPO_DIR}/program"
SLICES_DIR="${REPO_DIR}/tests/sml_slices"

POLYC_BIN="${POLYC_BIN:-$(command -v polyc || echo /botworkspace/installed/polyc)}"
if [[ ! -x "${POLYC_BIN}" ]]; then
  echo "[ERROR] polyc executable not found at ${POLYC_BIN}" >&2
  exit 1
fi

TMP_DIR="$(mktemp -d /tmp/obelisk_polyc_slices_XXXXXX)"
cleanup() {
  rm -rf "${TMP_DIR}"
}
trap cleanup EXIT INT TERM HUP

run_slice() {
  local slice_id="$1"
  local slice_file="$2"
  local max_layer="$3"
  local pass_marker="$4"

  local wrapper_ml="${TMP_DIR}/wrapper_${slice_id}.ML"
  local bin_out="${TMP_DIR}/bin_${slice_id}"
  local compile_log="${TMP_DIR}/compile_${slice_id}.log"

  {
    echo 'PolyML.use "mktd1/pedestal/00_preamble.ML";'
    echo 'PolyML.use "mktd1/pedestal/01_core_ast.ML";'
    echo 'PolyML.use "mktd1/pedestal/02_globvars.ML";'
    if [[ "${max_layer}" -ge 4 ]]; then
      echo 'PolyML.use "mktd1/pedestal/03_printers.ML";'
      echo 'PolyML.use "mktd1/pedestal/04_subst.ML";'
    fi
    if [[ "${max_layer}" -ge 6 ]]; then
      echo 'PolyML.use "mktd1/pedestal/05_rules.ML";'
      echo 'PolyML.use "mktd1/pedestal/06_definitions.ML";'
    fi
    if [[ "${max_layer}" -ge 8 ]]; then
      echo 'PolyML.use "mktd1/pedestal/07_theorems.ML";'
      echo 'PolyML.use "mktd1/tactics/08_tactics.ML";'
    fi
    echo "PolyML.use \"${SLICES_DIR}/${slice_file}\";"
  } > "${wrapper_ml}"

  echo "[POLYC] Compiling ${slice_id} (${slice_file}, layers 00..0${max_layer})..."
  if ! (cd "${PROGRAM_DIR}" && "${POLYC_BIN}" -o "${bin_out}" "${wrapper_ml}" > "${compile_log}" 2>&1); then
    echo "[FAIL] polyc compilation failed for ${slice_id}:" >&2
    tail -n 40 "${compile_log}" >&2
    exit 1
  fi

  echo "[RUN]   Executing standalone binary for ${slice_id}..."
  local run_out
  run_out="$("${bin_out}")"
  echo "${run_out}"
  if [[ "${run_out}" != *"${pass_marker}"* ]]; then
    echo "[FAIL] Missing pass marker '${pass_marker}' in ${slice_id} output" >&2
    exit 1
  fi
  rm -f "${bin_out}" "${wrapper_ml}" "${compile_log}"
}

FILTER="${1:-all}"

if [[ "${FILTER}" == "all" || "${FILTER}" == "slice_a" ]]; then
  run_slice "slice_a" "slice_a_ast.ML" 2 "[SLICE_A ALL TESTS PASSED]"
fi
if [[ "${FILTER}" == "all" || "${FILTER}" == "slice_b" ]]; then
  run_slice "slice_b" "slice_b_subst.ML" 4 "[SLICE_B ALL TESTS PASSED]"
fi
if [[ "${FILTER}" == "all" || "${FILTER}" == "slice_c" ]]; then
  run_slice "slice_c" "slice_c_definitions.ML" 6 "[SLICE_C ALL TESTS PASSED]"
fi
if [[ "${FILTER}" == "all" || "${FILTER}" == "slice_d" ]]; then
  run_slice "slice_d" "slice_d_rules_tactics.ML" 8 "[SLICE_D ALL TESTS PASSED]"
fi

echo "[ALL POLYC MODULAR SLICE TESTS PASSED]"
