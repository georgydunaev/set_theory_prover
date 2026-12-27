#!/usr/bin/env bash
# set_theory_prover/tools/check_selected.sh -- check a list of theorems, loading only what they use.
#
#   bash tools/check_selected.sh --mktd3 NAME...   # MKTD3 records / registered definitions
#   bash tools/check_selected.sh --mktd1 NAME...   # MKTD1A library theorems, definitions, entries
#
# It avoids the full load when only a few theorems changed.
#   --mktd3  loads dependent_syntax/eval/typechecker and verified_theorems.ML with the
#            selection hook set: only the selected records, the definitions they use (closed
#            under definition bodies) are checked.
#   --mktd1  loads the pedestal and the library chain of mktd1/library/foundations.ML up to the last file
#            that holds a selected name (OBELISK_CHECK_UPTO); the generators of
#            def_generators_apply.ML run only for selected definitions; index entries
#            (entries.ML, entry_proofs.ML) load only when an entry is selected, and then only
#            the selected entries are checked. Library theorems are checked by the pedestal when
#            their file is loaded, so a clean load up to their file is their PASS.
# Output: one line per name, PASS / FAIL / UNKNOWN; exit 0 only if every name passed.
# A selected check is a development aid: it never writes reports, and the gate
# (tools/verify_pedestals.sh) and the detached site run refuse to start with OBELISK_CHECK_ONLY set.
set -u
REPO="$(cd "$(dirname "$0")/.." && pwd)"
MODE="${1:-}"; shift || true
[ "${MODE}" = --mktd1 ] || [ "${MODE}" = --mktd3 ] || { echo "Usage: $0 --mktd1|--mktd3 NAME..." >&2; exit 2; }
[ "$#" -ge 1 ] || { echo "Give at least one name." >&2; exit 2; }
NAMES="$(IFS=,; echo "$*")"
TIMEOUT="${CHECK_TIMEOUT:-110}"
[ "${MODE}" = --mktd1 ] && TIMEOUT="${CHECK_TIMEOUT:-900}"

# One Poly/ML at a time (same locks as tools/verify_pedestals.sh).
mkdir -p "${REPO}/build" || exit 1
exec 9>"${REPO}/build/pedestal-gate.lock"
flock -n 9 || { echo "A pedestal verification is running" >&2; exit 1; }
MEM_MAX="$(cat /sys/fs/cgroup/memory.max 2>/dev/null || echo max)"
if [ -d /botworkspace/testing ] && [ "${MEM_MAX}" != max ] && [ "${MEM_MAX}" -lt 8589934592 ]; then
  exec 8>/botworkspace/testing/poly.lock
  flock -n 8 || { echo "The detached testing run is using Poly/ML; try again later" >&2; exit 1; }
fi

LOG="$(mktemp)"
trap 'rm -f "${LOG}"' EXIT

if [ "${MODE}" = --mktd3 ]; then
  (cd "${REPO}" && OBELISK_CHECK_ONLY="${NAMES}" timeout "${TIMEOUT}" poly -q --maxheap 1500 > "${LOG}" 2>&1 <<'EOF'
use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML";
use "program/shared/libs/check_selection.ML";
use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
mktd3CheckSelection := SOME CheckSelection.wants;
use "program/mktd3/library/verified_theorems.ML";
EOF
  )
  RC=$?
  UPTO=""
else
  # Library chain of mktd1/library/foundations.ML, in load order.
  UPTO="$(python3 - "${REPO}/program" "$@" <<'PY'
import re, sys, os
prog = sys.argv[1]; names = sys.argv[2:]
chain = []
src = open(os.path.join(prog, "mktd1/library/foundations.ML")).read()
chain = re.findall(r'(?:use|readTheory)IfNeeded "([^"]+)"', src)
index = open(os.path.join(prog, "mktd1/library/entries.ML")).read()
last = -1; need_index = False
for n in names:
    if re.search(r'\("%s",' % re.escape(n), index):
        need_index = True; continue
    # [WHY] a .mktd1 file of the chain (PLAN 12) names its theorems with "lemma NAME :"
    pat = re.compile(r'(\bval\s+%s\b|name\s*=\s*"%s"|^lemma\s+%s\s*:)' % (re.escape(n), re.escape(n), re.escape(n)), re.M)
    hit = None
    for i, f in enumerate(chain):
        p = os.path.join(prog, f)
        if os.path.exists(p) and pat.search(open(p).read()):
            hit = i; break
    if hit is None:
        # pedestal-level definitions (mktd1/pedestal/) are registered before the chain; their
        # generators run in the last file of the chain
        for f in sorted(os.listdir(os.path.join(prog, "mktd1", "pedestal"))):
            if f.endswith(".ML") and pat.search(open(os.path.join(prog, "mktd1", "pedestal", f)).read()):
                hit = len(chain) - 1; break
    if hit is None:
        print("UNKNOWN:" + n); continue
    if n.startswith(("def_", "Def")):
        hit = len(chain) - 1          # definitions are checked by def_generators_apply.ML
    last = max(last, hit)
if need_index:
    print("mktd1/library/entry_proofs.ML")     # the whole library, then the selected entries (mktd1/library/demo.ML)
else:
    print(chain[last] if last >= 0 else "")
PY
)"
  if echo "${UPTO}" | grep -q "^UNKNOWN:"; then
    echo "${UPTO}" | sed -n 's/^UNKNOWN:/[check-selection] UNKNOWN /p'
    exit 1
  fi
  echo "[check-selection] MKTD1A: loading the library chain up to ${UPTO:-the index}"
  (cd "${REPO}/program" && OBELISK_CHECK_ONLY="${NAMES}" OBELISK_CHECK_UPTO="${UPTO}" \
     timeout "${TIMEOUT}" poly -q --maxheap 3300 --use mktd1/main/all.ML </dev/null > "${LOG}" 2>&1)
  RC=$?
fi

grep "^\[check-selection\]" "${LOG}"
ERR="$(grep -n -E "^Exception-|Exception- |^Error-|: error:|Static Errors|raised at" "${LOG}" | head -5)"
FAILED=0
if [ "${RC}" -ne 0 ] || [ -n "${ERR}" ]; then
  echo "[check-selection] the load stopped with an error (exit ${RC}):"
  [ -n "${ERR}" ] && echo "${ERR}"
  tail -15 "${LOG}"
  FAILED=1
fi
for n in "$@"; do
  if grep -q "^\[check-selection\] \(PASS\|FAIL\) [a-z]* ${n}\b" "${LOG}"; then
    grep -q "^\[check-selection\] FAIL [a-z]* ${n}\b" "${LOG}" && FAILED=1
  elif [ "${MODE}" = --mktd1 ] && [ "${FAILED}" = 0 ] && [ -n "${UPTO}" ]; then
    echo "[check-selection] PASS library ${n} (built by the pedestal while loading up to ${UPTO})"
  else
    echo "[check-selection] UNKNOWN ${n}"; FAILED=1
  fi
done
exit "${FAILED}"
