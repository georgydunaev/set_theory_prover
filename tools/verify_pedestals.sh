#!/usr/bin/env bash
# set_theory_prover/tools/verify_pedestals.sh -- one-command pedestal verification (GitLab #8082).
#
# GitHub runs only the small checks of tools/changed_checks.py, so this script is the gate to run before
# merging pedestal changes (--changed) or regenerating obeliskproofassistant.github.io/generated/.
#
#   bash tools/verify_pedestals.sh --changed   # before a merge: only the steps that read a changed file
#   bash tools/verify_pedestals.sh             # every step of the standard gate
#   bash tools/verify_pedestals.sh --full --because "REASON"   # + step 6 always, + slow tests; else refused
#
# Which steps --changed repeats, and why full runs are refused: docs/reference/CHECKS_AND_RUNS.md, "What runs again".
#
# Fast mode:
#   1. MKTD1A pedestal layers 00-07 compile, with the sealed Thm (structure ThmWithPrf :> THM_PEDESTAL)
#   2. negative test: making (stmt, prf) : Thm outside the pedestal must be a type error
#  2c. negative test: a formula bound as a Prf must be a type error
#  2d. negative test: the retired proof constructors PCheat_prf, PS1_prf, PHenkin_prf (D9) do not exist
#  2e. named theorems (#8220): a citation derives the stored statement and footprint; an unknown
#      name and a second statement under a taken name are rejected
#   3. MKTD3 chain loads: all theorem records, context well-formedness, labels "usage discouraged",
#      proof_expressions, variant_bridge
#   3b. MKTD3 assistant (program/bridge/assistant.ML): .mktd3 programs, bridge, TProp cross-check
#   3c. MKTD3 theory export reads back to the same statements and proofs (PLAN 11 step 2, #8420)
#   4. MKTD3 formation-rule slice (tests/sml_slices/slice_e_mktd3_formation_rules.ML)
#   5. regenerate docs/generated/MKTD3_AXIOM_FOOTPRINT.txt (fails only if the generator fails)
#   5c/5d. SML strings contain no Unicode / character codes and no HTML tags (tests/)
#  4g. proof-term slice (tests/sml_slices/slice_k_proof_terms.ML)
#  4ab2. MKTD3 W-types (slice ak, #8226)
#  4ab4. MKTD3 small types (slice ao, #8228)
#  4ab5. strict MKTD2 rules (slice ap, #8231)
#  4ab3. MKTD3 symbol references
#  4h/4i. regressions of the external soundness report 2026-11-28 (slices l, m)
#  4j. second soundness audit 2026-11-28: proofs of False of the same kinds (slice n)
#  5j. formerly ungated quick unit tests (#8189); step 7 (--full) runs the slow ones
# --changed and --full also load program/mktd1/main/all.ML (every MKTD1A entry and proof; it runs
# EntryProofs.check_all, which checks the proof term of every index entry).
#
# On success writes a source-fingerprinted build/PEDESTAL_PASS.json. Exit status 0 = pass.

set -u
REPO="$(cd "$(dirname "$0")/.." && pwd)"
PROG="${REPO}/program"
usage() { echo "Usage: $0 [fast|--changed|--full --because REASON]" >&2; exit 2; }
MODE="${1:-fast}"
REASON=""
case "${MODE}" in
  fast|--changed) [ "$#" -le 1 ] || usage ;;
  --full)
    # The scheduled full run (tools/regen_site_detached.sh) sets OBELISK_FULL_RUN.
    if [ -n "${OBELISK_FULL_RUN:-}" ] && [ "$#" -eq 1 ]; then REASON="scheduled full run"
    elif [ "$#" -eq 3 ] && [ "$2" = --because ] && [ -n "$3" ]; then REASON="$3"
    else
      echo "Full runs have a schedule (docs/reference/CHECKS_AND_RUNS.md, \"What runs again\"). Use --changed, or give a reason: --full --because \"REASON\"" >&2
      exit 2
    fi ;;
  *) usage ;;
esac
# The files that each step opens (tools/step_memory.py): the gate runs under strace, and the steps announce themselves
# with mark. Without strace nothing is remembered, so --changed then runs every step.
# [WHY] -D: this process keeps its number, so a signal from the caller reaches the gate and not strace.
# --seccomp-bpf: only the listed calls stop a program; without it every call does.
if [ -z "${OBELISK_GATE_TRACE+set}" ]; then
  export OBELISK_GATE_TRACE=""
  if strace -D -f -qq --seccomp-bpf -e trace=none true 2>/dev/null; then
    mkdir -p "${REPO}/build"
    OBELISK_GATE_TRACE="$(mktemp "${REPO}/build/trace.XXXXXXXX")" || exit 1
    exec strace -D -f -q -y -s 4096 --seccomp-bpf -e signal=none -e trace=openat,clone,?clone3,?fork,?vfork \
      -o "${OBELISK_GATE_TRACE}" bash "$0" "$@"
  fi
  echo "strace is missing or may not run: no step is remembered"
fi
TRACE="${OBELISK_GATE_TRACE}"
unset OBELISK_GATE_TRACE
trap '[ -z "${TRACE}" ] || rm -f "${TRACE}"' EXIT   # when the gate refuses to start; later the file is in its log folder
# [WHY] A selected check (tools/check_selected.sh) is partial; the gate never runs under it.
[ -z "${OBELISK_CHECK_ONLY:-}" ] || { echo "verify_pedestals.sh refuses to run with OBELISK_CHECK_ONLY set" >&2; exit 2; }
# [WHY] Concurrent gates race on the footprint and the success certificate.
mkdir -p "${REPO}/build" || exit 1
exec 9>"${REPO}/build/pedestal-gate.lock"
flock -n 9 || { echo "Another pedestal verification is running" >&2; exit 1; }
# [WHY] 4 GiB container: never beside the detached testing run (tools/regen_site_detached.sh),
# which sets OBELISK_POLY_LOCK_HELD for its own gate. Not needed with 8 GiB or more.
MEM_MAX="$(cat /sys/fs/cgroup/memory.max 2>/dev/null || echo max)"
if [ -z "${OBELISK_POLY_LOCK_HELD:-}" ] && [ -d /botworkspace/testing ] \
   && [ "${MEM_MAX}" != max ] && [ "${MEM_MAX}" -lt 8589934592 ]; then
  exec 8>/botworkspace/testing/poly.lock
  flock -n 8 || { echo "The detached testing run is using Poly/ML (4 GiB limit); see bash tools/regen_site_detached.sh --status" >&2; exit 1; }
fi
# [WHY] tools/heap_debug.sh, which tests/test_mktd1_reader.py calls, takes the same locks: without this it would wait
# for the gate that runs it.
export OBELISK_POLY_LOCK_HELD=1
# Only --changed uses what tools/libraries.py remembers of the libraries; the other modes load each from its source.
[ "${MODE}" = --changed ] || export OBELISK_LIBRARIES_AGAIN=1
# Keep each invocation's diagnostics with its starting source fingerprint.
log_root="${REPO}/build/pedestal-gate-logs"
mkdir -p "${log_root}" || exit 1
revision="$(git -C "${REPO}" rev-parse --short HEAD)" || exit 1
TMP="$(mktemp -d "${log_root}/${revision}.XXXXXXXX")" || exit 1
echo "Pedestal gate logs: ${TMP}"
# [WHY] A pass of --changed is no pass of the whole gate, so it neither ends nor replaces the certificate.
[ "${MODE}" = --changed ] || python3 "${REPO}/tools/pedestal_pass.py" begin "${TMP}/sources.json" || exit 1
FAILED=0
# The page ends with this process; it must not keep the locks (8, 9) or the output of the gate.
: > "${TMP}/progress.log"
python3 "${REPO}/tools/gate_progress.py" "${TMP}/progress.log" "$$" "${MODE}" </dev/null > "${TMP}/progress.err" 2>&1 8>&- 9>&- &
echo "Progress page: ${REPO}/build/gate_progress.html"
python3 "${REPO}/tools/step_memory.py" plan "${TMP}" || exit 1
[ -z "${TRACE}" ] || mv "${TRACE}" "${TMP}/trace"
# mark begin|pass ID: an attempt to open a path that does not exist; only the trace sees it.
mark() { { : < "/obelisk-gate-mark/$1/$2"; } 2>/dev/null; return 0; }
# step TITLE && TEST: runs TEST, unless this is --changed and the files of the last PASS are unchanged. step_always: for
# steps that look at file names or at every file, and take a second or two.
# [WHY] Each step shows its duration before the result, so
# the slow steps can be named; lines still end in PASS/FAIL for the parsers (run_progress.py,
# regen_site_detached.sh).
SKIPPED=0
unchanged() { [ "${MODE}" = --changed ] && grep -qxF -- "$1" "${TMP}/unchanged"; }
step_always() {
  STEP_T0=${SECONDS}; STEP="$1"; printf '%-62s' "$1"; echo "$1" >> "${TMP}/progress.log"; mark begin "${STEP%%.*}"
}
step() {
  if unchanged "${1%%.*}"; then SKIPPED=$(( SKIPPED + 1 )); printf '%s\t0\tSKIP\n' "$1" >> "${TMP}/progress.log"; return 1; fi
  step_always "$1"
}
took() { printf '%5ss ' "$(( SECONDS - ${STEP_T0:-SECONDS} ))"; printf '%s\t%s\t%s\n' "${STEP}" "$(( SECONDS - STEP_T0 ))" "$1" >> "${TMP}/progress.log"; }
# [WHY] A test that skipped itself, because a program is missing, has shown nothing: unittest ends with status 0, but
# the test is not remembered as passed, and the end of the gate names it (tools/skipped_tests.py). It does not fail the gate.
skips() { grep -qE '^(OK|NO TESTS RAN) \(.*skipped=' "$1"; }
ok()   { { [ -n "${1:-}" ] && skips "$1"; } || mark pass "${STEP%%.*}"; took PASS; echo "PASS"; }   # ok [LOG of unittest -v]
# [WHY] A slice prints "slice_x: <passed>/<total> passed"; the gate requires passed = total
# without a hard-coded count.
all_passed() { awk -v s="$1:" '$1 == s { split($2, a, "/"); if (a[1] == a[2] && $3 == "passed") ok = 1 } END { exit !ok }' "$2"; }
bad()  { took FAIL; echo "FAIL"; FAILED=1; [ -n "${1:-}" ] && sed 's/^/    /' "$1" | tail -15; }
MEMORY_LIMIT="$(cat /sys/fs/cgroup/memory.max 2>/dev/null || echo max)"
[ "${MEMORY_LIMIT}" != max ] || MEMORY_LIMIT=$(( $(awk '/^MemTotal:/ {print $2}' /proc/meminfo) * 1024 ))
# slice TITLE SECONDS MAXHEAP FILE: a test file that is a process of its own. It waits for run_slices, which runs several
# at a time in the cloud (operator, 2026-12-28); each needs at most 2 GB. Elsewhere they run one after another.
SLICE_LANES=1
if [ "${CLAUDE_CODE_REMOTE:-}" = true ] && [ "${MEMORY_LIMIT}" -ge 12884901888 ]; then SLICE_LANES=3; fi
LONG_SLICES=(); SLICES=()
slice() {
  if unchanged "${1%%.*}"; then SKIPPED=$(( SKIPPED + 1 )); printf '%s\t0\tSKIP\n' "$1" >> "${TMP}/progress.log"
  elif [ "$2" -gt 90 ]; then LONG_SLICES+=("$@")   # the longest first, so that none is left alone at the end
  else SLICES+=("$@"); fi
}
run_slice() {  # one slice; its lines are printed together when it ends
  local name log verdict=PASS t0=${SECONDS} id="${1%%.*}"
  name="$(basename "$4" .ML)"; log="${TMP}/${name}.log"; name="$(cut -d_ -f1,2 <<< "${name}")"
  echo "$1" >> "${TMP}/progress.log"; mark begin "${id}"
  (cd "${REPO}" && timeout "$2" poly -q --maxheap "$3" --use "$4" </dev/null > "${log}" 2>&1) \
    && { all_passed "${name}" "${log}" || grep -q "^${name}: OK" "${log}"; } || verdict=FAIL
  [ "${verdict}" = FAIL ] || mark pass "${id}"
  printf '%s\t%s\t%s\n' "$1" "$(( SECONDS - t0 ))" "${verdict}" >> "${TMP}/progress.log"
  printf '%s\n' "$(printf '%-62s%5ss %s\n' "$1" "$(( SECONDS - t0 ))" "${verdict}"
    [ "${verdict}" = PASS ] || tail -15 "${log}" | sed 's/^/    /')"
  [ "${verdict}" = PASS ]
}
run_slices() {
  set -- "${LONG_SLICES[@]}" "${SLICES[@]}"
  [ "$#" -gt 0 ] || return 0
  export REPO TMP; export -f run_slice mark all_passed
  printf '%s\0' "$@" | xargs -0 -n 4 -P "${SLICE_LANES}" bash -c 'run_slice "$@"' _ || FAILED=1
}

step_always "0a. every Python regression has one validation tier"
if python3 "${REPO}/tools/check_gate_coverage.py" > "${TMP}/test-tiers.log" 2>&1; then
  ok
else
  bad "${TMP}/test-tiers.log"
fi

step_always "0b. paths named in documents exist (#8516)"
if python3 "${REPO}/tools/check_document_paths.py" > "${TMP}/document-paths.log" 2>&1; then ok; else bad "${TMP}/document-paths.log"; fi

step "0. pedestal-pass provenance regressions" &&
if python3 -m unittest discover -s "${REPO}/tests" -p test_pedestal_pass.py > "${TMP}/pass.log" 2>&1; then
  ok
else
  bad "${TMP}/pass.log"
fi

# 1. pedestal layers 00-07
for i in 00_preamble 01_core_ast 02_globvars 03_printers 04_subst 05_rules 06_definitions 07_theorems; do
  echo "val _ = PolyML.use \"mktd1/pedestal/${i}.ML\";"
done > "${TMP}/k07.ML"
step "1. MKTD1A pedestal layers 00-07 compile (sealed Thm)" &&
if (cd "${PROG}" && timeout 110 poly -q --maxheap 2000 --use "${TMP}/k07.ML" </dev/null > "${TMP}/k07.log" 2>&1) \
   && grep -q "^structure ThmWithPrf: THM_PEDESTAL" "${TMP}/k07.log"; then ok; else bad "${TMP}/k07.log"; fi

# 2d. D9: no constructor for a proof without a derivation in the proof datatype (replaces a runtime rejection test)
cp "${TMP}/k07.ML" "${TMP}/retired.ML"
echo 'val _ = (PCheat_prf, PS1_prf, PHenkin_prf);' >> "${TMP}/retired.ML"
step "2d. retired Prf constructors (D9) do not compile" &&
if (cd "${PROG}" && timeout 110 poly -q --maxheap 2000 --use "${TMP}/retired.ML" </dev/null > "${TMP}/retired.log" 2>&1); then
  bad "${TMP}/retired.log"
elif grep -q "(PCheat_prf) has not been declared" "${TMP}/retired.log" \
     && grep -q "(PS1_prf) has not been declared" "${TMP}/retired.log" \
     && grep -q "(PHenkin_prf) has not been declared" "${TMP}/retired.log"; then ok; else bad "${TMP}/retired.log"; fi

# 2. a pair made outside the pedestal is no Thm
cp "${TMP}/k07.ML" "${TMP}/outside.ML"
echo 'val invalid : Thm = (Thm.Stmt_Expression Thm.A13_closed, Thm.prf Thm.A13_closed);' >> "${TMP}/outside.ML"
step "2. a pair (stmt, prf) made outside is no Thm" &&
if (cd "${PROG}" && timeout 110 poly -q --maxheap 2000 --use "${TMP}/outside.ML" </dev/null > "${TMP}/outside.log" 2>&1); then
  bad "${TMP}/outside.log"
elif grep -q "Pattern and expression have incompatible types" "${TMP}/outside.log"; then ok; else bad "${TMP}/outside.log"; fi

# 2e. #8220 named theorems
cp "${TMP}/k07.ML" "${TMP}/named.ML"
cat >> "${TMP}/named.ML" <<'EOF2'
val verum = Thm.A13_closed;
val cited = Thm.name_theorem "gate_verum" verum;
val _ = if Thm.derive (Thm.prf cited) = Thm.Stmt_Expression verum
        then print "NAMED_DERIVE_OK\n" else print "NAMED_DERIVE_WRONG\n";
val _ = if Thm.axioms_used (Thm.prf cited) = ["axm_prop_verum"]
        then print "NAMED_FOOTPRINT_OK\n" else print "NAMED_FOOTPRINT_WRONG\n";
val _ = (Thm.name_theorem "gate_verum" verum; print "NAMED_SAME_OK\n");
val _ = (Thm.check (Prf_id (PThm_prf "gate_no_such_name")); print "NAMED_UNKNOWN_ACCEPTED\n")
        handle _ => print "NAMED_UNKNOWN_REJECTED\n";
val _ = (Thm.name_theorem "gate_verum" Thm.A0_closed; print "NAMED_TAKEN_ACCEPTED\n")
        handle _ => print "NAMED_TAKEN_REJECTED\n";
EOF2
step "2e. named theorems: citation, footprint, unknown and taken names" &&
if (cd "${PROG}" && timeout 110 poly -q --maxheap 2000 --use "${TMP}/named.ML" </dev/null > "${TMP}/named.log" 2>&1);
   grep -q "NAMED_DERIVE_OK" "${TMP}/named.log" && grep -q "NAMED_FOOTPRINT_OK" "${TMP}/named.log" \
   && grep -q "NAMED_SAME_OK" "${TMP}/named.log" && grep -q "NAMED_UNKNOWN_REJECTED" "${TMP}/named.log" \
   && grep -q "NAMED_TAKEN_REJECTED" "${TMP}/named.log"; then ok; else bad "${TMP}/named.log"; fi

# 2c. a formula is not a proof: binding one as a Prf must be a type error (2026-11-28: the
#     site showed the formula constructor "TpProper (X)" as the proof term of def_is_proper_class)
cp "${TMP}/k07.ML" "${TMP}/notprf.ML"
echo 'val not_a_proof : Prf = EInject (HP (TpProper (EVar GlobVar.vK)));' >> "${TMP}/notprf.ML"
step "2c. a formula in place of a proof term is a type error" &&
if (cd "${PROG}" && timeout 110 poly -q --maxheap 2000 --use "${TMP}/notprf.ML" </dev/null > "${TMP}/notprf.log" 2>&1); then
  bad "${TMP}/notprf.log"
elif grep -q "Pattern and expression have incompatible types" "${TMP}/notprf.log"; then ok; else bad "${TMP}/notprf.log"; fi

# 3. MKTD3 chain
cat > "${TMP}/m2.ML" <<'EOF'
use "shared/libs/unicodedefs.ML"; use "shared/libs/system_names.ML"; use "mktd3/pedestal/mktd3_pedestal.ML";
use "mktd3/library/verified_theorems.ML"; use "mktd3/surface/proof_expressions.ML"; use "bridge/variant_bridge.ML";
use "mktd3/library/demo_types.ML";
val _ = case DemoTypes.illTypedStatements VerifiedTheorems.globalTheoremContext of
          [] => print "DEMO_TYPES_OK\n"
        | bad => raise Fail ("demo_types.ML statements are not propositions: " ^ String.concatWith "; " bad);
use "../tests/discouraged_usage_mktd3.ML";
EOF
step "3. MKTD3 chain (records, context, labels, bridge)" &&
if (cd "${PROG}" && timeout 110 poly -q --maxheap 1500 --use "${TMP}/m2.ML" </dev/null > "${TMP}/m2.log" 2>&1) && grep -q DEMO_TYPES_OK "${TMP}/m2.log" \
   && grep -q "^discouraged_usage_mktd3: OK" "${TMP}/m2.log"; then ok; else bad "${TMP}/m2.log"; fi

# 3b. MKTD3 assistant: .mktd3 programs, bridge proof programs and the cross-check of every
#     bridged statement as a well-formed TProp (it failed 143/146 unnoticed until 2026-11-24,
#     because no gate step ran it).
step "3b. MKTD3 assistant (.mktd3, bridge, elaboration)" &&
if (cd "${REPO}" && timeout 110 poly -q --maxheap 1500 --use program/bridge/assistant.ML </dev/null > "${TMP}/ho.log" 2>&1) \
   && ! grep -q "^\[FAIL\]" "${TMP}/ho.log" && grep -q "Cross-checked .* well-formed TProp" "${TMP}/ho.log"; then ok; else bad "${TMP}/ho.log"; fi

# [WHY] Not tools/mktd3_theory_export.sh: it takes build/pedestal-gate.lock, which this gate holds.
step "3c. MKTD3 theory export reads back (PLAN 11 step 2, #8420)" &&
if (cd "${PROG}" && OBELISK_THEORY_EXPORT="${TMP}/theory_export.txt" timeout 110 poly -q --maxheap 1500 \
      --use mktd3/theories/check_theory_roundtrip.ML </dev/null > "${TMP}/roundtrip.log" 2>&1) \
   && grep -q "^ROUNDTRIP_OK " "${TMP}/roundtrip.log"; then ok; else bad "${TMP}/roundtrip.log"; fi

# 4. formation-rule slice
slice "4. MKTD3 formation-rule slice" 60 1500 tests/sml_slices/slice_e_mktd3_formation_rules.ML

slice "4b. MKTD1A reflection-rule & Fm0 stratification slice" 90 2000 tests/sml_slices/slice_f_reflection_rules.ML

slice "4c. Carry-over audit slice (#8091)" 90 2000 tests/sml_slices/slice_g_carryover_audit.ML

slice "4d. MKTD1A slice of refused proofs (audit 2026-11-26)" 90 2000 tests/sml_slices/slice_h_refusals.ML

slice "4e. MKTD1A substitution properties, every binder kind" 90 2000 tests/sml_slices/slice_i_subst_properties.ML
slice "4f. MKTD3 slice of refused proofs (audit 2026-11-26, TKT-024)" 90 1500 tests/sml_slices/slice_j_mktd3_refusals.ML
slice "4g. proof terms are proof terms (typed Prf, derive, every definition)" 90 2000 tests/sml_slices/slice_k_proof_terms.ML
slice "4h. external soundness report 2026-11-28, MKTD1A (#8109)" 90 2000 tests/sml_slices/slice_l_soundness_report.ML
slice "4i. external soundness report 2026-11-28, MKTD3 alpha (#8110)" 90 1500 tests/sml_slices/slice_m_mktd3_alpha.ML
slice "4j. second soundness audit 2026-11-28, MKTD1A (slice n)" 90 2000 tests/sml_slices/slice_n_audit_2026_11_28.ML
slice "4k. definition identity and alias provenance (slice o)" 90 2000 tests/sml_slices/slice_o_definition_identity.ML
slice "4l. MKTD3 signature separation and binder contexts (slice p)" 60 1500 tests/sml_slices/slice_p_mktd3_contexts.ML

step "4m. exporter certificate integration regressions" &&
if python3 -B -m unittest discover -v -s "${REPO}/tests" -p test_export_pedestal_gate.py > "${TMP}/export.log" 2>&1; then ok "${TMP}/export.log"
else bad "${TMP}/export.log"; fi

slice "4n. immutable ordinary definition certificates, two threads (slice q)" 90 2000 tests/sml_slices/slice_q_frozen_definitions.ML
slice "4o. MKTD3 simultaneous definition instantiation (slice r)" 60 1500 tests/sml_slices/slice_r_mktd3_instantiation.ML
slice "4p. MKTD3 class membership sethood guards (slice s, GitHub #316)" 60 1500 tests/sml_slices/slice_s_mktd3_membership_guards.ML
slice "4q. MKTD1A membership definition guards (slice u)" 90 2000 tests/sml_slices/slice_u_membership_definitions.ML
slice "4r. pedestal equality by structure (slice v)" 90 2000 tests/sml_slices/slice_v_pedestal_equality.ML

step "4s. Peano report provenance and downloadable SML bundle" &&
if python3 -B -m unittest discover -v -s "${REPO}/tests" -p test_peano_export.py > "${TMP}/peano.log" 2>&1; then ok "${TMP}/peano.log"; else bad "${TMP}/peano.log"; fi

slice "4t. shared NBG elaboration checks declared statements" 60 1500 tests/sml_slices/slice_w_proof_expression_to_pedestal.ML
slice "4t2. MKTD3 proof expressions unfold as the pedestal does (slice ar, #8509)" 60 1500 tests/sml_slices/slice_ar_mktd3_unfolding.ML
slice "4u. foundation elaboration and guarded power membership" 60 1500 tests/sml_slices/slice_x_nbg_foundation.ML
slice "4v. MKTD1A defined binders and rule BinderDef (slice y)" 90 2000 tests/sml_slices/slice_y_binder_definitions.ML
slice "4w. MKTD1A core and extensions of each rule (slice z, #8114)" 90 2000 tests/sml_slices/slice_z_core_marking.ML
slice "4w2. MKTD1A table of axioms, one test for each row (slice at)" 90 2000 tests/sml_slices/slice_at_axiom_table.ML
slice "4w3. MKTD1A one sort of types with a size condition, D8 (slice au, #8132)" 90 2000 tests/sml_slices/slice_au_one_sort_of_types.ML
slice "4w4. MKTD1A principles beyond the core together (slice av)" 90 2000 tests/sml_slices/slice_av_principles_together.ML
slice "4x. MKTD1A contexts are sets, D6 (slice aa, #8130)" 90 2000 tests/sml_slices/slice_aa_contexts_as_sets.ML
slice "4y. MKTD3 pair definition and evaluation limit, M1/M5 (slice ab, #8133, #8136)" 90 2000 tests/sml_slices/slice_ab_mktd3_definitions_fuel.ML
slice "4z. MKTD3 guarded domain and family values (slice ac)" 90 1500 tests/sml_slices/slice_ac_mktd3_family_values.ML
slice "4aa. MKTD3 literal computation and ODL source fidelity (slice ad)" 90 1500 tests/sml_slices/slice_ad_mktd3_computation.ML
slice "4ab. MKTD3 Prop transport and derived equality (slice ae)" 90 1500 tests/sml_slices/slice_ae_mktd3_transport.ML

step "4ab3. MKTD3 symbol references resolve (tests/test_mktd3_references.ML; was ungated)" &&
if (cd "${REPO}/program" && timeout 90 poly -q --maxheap 1500 < ../tests/test_mktd3_references.ML > "${TMP}/m2ref.log" 2>&1) \
   && ! grep -qE '^Exception|error:' "${TMP}/m2ref.log"; then ok; else bad "${TMP}/m2ref.log"; fi

slice "4ab2. MKTD3 W-types: formation, sup, wrec and its computation (slice ak, #8226)" 90 1500 tests/sml_slices/slice_ak_mktd3_w_types.ML
slice "4ab4. MKTD3 small types: SmallType n, smallness and one-way subsumption (slice ao, #8228)" 90 1500 tests/sml_slices/slice_ao_small_types.ML
slice "4ab5. Strict MKTD2 rules R1, R4, R5 (slice ap, #8231)" 90 1500 tests/sml_slices/slice_ap_strict_mktd2.ML
slice "4ab6. MKTD3 definitions of the .mktd3 files: refusals, both forms (slice aq, #8485)" 90 1500 tests/sml_slices/slice_aq_mktd3_definitions.ML
slice "4ab7. MKTD3 signatures, levels of propositions, uniqueness of pairs, large types as values, two threads (slice as, GitHub #206 to #213, #317)" 90 1500 tests/sml_slices/slice_as_mktd3_signatures.ML

slice "4ac. ODL modules and arithmetic compiler bootstrap (slice af)" 90 1500 tests/sml_slices/slice_af_odl_bootstrap.ML
slice "4ad. full normalization, bounded conversion and witness inspection (slice ag)" 90 1500 tests/sml_slices/slice_ag_mktd3_normalization.ML
slice "4ae. native lists, bytecode and ODL proof checker (slice ah)" 180 1500 tests/sml_slices/slice_ah_lists_bootstrap.ML

step "4af. serialized ODL bytecode boundary" &&
if python3 -B -m unittest discover -s "${REPO}/tests" -p test_odl_bytecode.py > "${TMP}/bytecode.log" 2>&1; then ok; else bad "${TMP}/bytecode.log"; fi

slice "4ag. fixed sums and dependent binary trees (slice ai)" 90 1500 tests/sml_slices/slice_ai_sum_tree.ML
slice "4ah. ODL and MKTD1A finite-proof correspondence (slice aj)" 180 1500 tests/sml_slices/slice_aj_typed_checker.ML
slice "4ai. proof-producing ODL checker (slice ak)" 90 1500 tests/sml_slices/slice_ak_certified_checker.ML

step "4aj. serialized proof boundary and resource failures" &&
if python3 -B -m unittest discover -s "${REPO}/tests" -p test_odl_proof.py > "${TMP}/proof.log" 2>&1; then ok; else bad "${TMP}/proof.log"; fi

slice "4ak. transparent local definitions (slice al)" 90 1500 tests/sml_slices/slice_al_transparent_let.ML
slice "4al. checked compiler stack invariant (slice am)" 180 1500 tests/sml_slices/slice_am_certified_compiler.ML
slice "4am. ODL reporting and execution share source semantics (slice an)" 90 1500 tests/sml_slices/slice_an_odl_facade.ML
slice "4an. MKTD1A rules of the connectives of lists and left rules (slice ao, #8125)" 90 1500 tests/sml_slices/slice_ao_left_rules.ML
run_slices

# [WHY] A stale generated report is not a defect. The gate regenerates the
# reports; the detached run commits docs/generated/ (tools/regen_site_detached.sh).
step "5. regenerate docs/generated/MKTD3_AXIOM_FOOTPRINT.txt" &&
if (cd "${REPO}" && timeout 110 poly -q --maxheap 1500 --use tools/mktd3_axiom_footprint.ML </dev/null > "${TMP}/fp.log" 2>&1); then ok
else bad "${TMP}/fp.log"; fi

step_always "5b. symbol registry cites only existing pedestal names"
if python3 "${REPO}/tools/check_symbol_ctors.py" > "${TMP}/ctors.log" 2>&1; then ok; else bad "${TMP}/ctors.log"; fi

# [WHY] One change in one file: characters only by name from
# shared/libs/unicodedefs.ML, HTML only through htmltags.ML. Never remove or weaken these steps to pass.
step_always "5c. no Unicode or character codes in SML strings"
if python3 -B -m unittest discover -s "${REPO}/tests" -p test_unicode_in_source.py > "${TMP}/unicode.log" 2>&1; then ok; else bad "${TMP}/unicode.log"; fi

step_always "5c2. sentences about syntax: quotation signs (docs/want/PRESENTATION_RULES.md)"
if python3 -B -m unittest discover -s "${REPO}/tests" -p test_prose_quotation.py > "${TMP}/prose.log" 2>&1; then ok; else bad "${TMP}/prose.log"; fi

step_always "5d. no HTML tags in SML strings outside htmltags.ML"
if python3 -B -m unittest discover -s "${REPO}/tests" -p test_html_in_source.py > "${TMP}/htmltags.log" 2>&1; then ok; else bad "${TMP}/htmltags.log"; fi

# [WHY] A name has at most one kind marker (def, thm, axm, ...).
step_always "5k. at most one kind marker per name"
if python3 -B -m unittest discover -s "${REPO}/tests" -p test_one_kind_marker.py > "${TMP}/markers.log" 2>&1; then ok; else bad "${TMP}/markers.log"; fi

# [WHY] #8114: one axiom list for both systems; an MKTD1A pedestal axiom without a row fails here.
step_always "5e. every MKTD1A pedestal axiom is paired with MKTD3 (#8114)"
if python3 -B -m unittest discover -s "${REPO}/tests" -p test_mktd_axiom_table.py > "${TMP}/axtable.log" 2>&1; then ok; else bad "${TMP}/axtable.log"; fi

# [WHY] #8125: every pedestal rule has a row in the evidence register; a new rule or slice changes it.
step_always "5f. regenerate the evidence register and the program inventory (#8125)"
if python3 "${REPO}/tools/evidence_register.py" > "${TMP}/evidence.log" 2>&1 \
   && python3 "${REPO}/tools/program_inventory.py" >> "${TMP}/evidence.log" 2>&1 \
   && python3 "${REPO}/tools/program_inventory.py" --check >> "${TMP}/evidence.log" 2>&1; then ok; else bad "${TMP}/evidence.log"; fi

# [WHY] #8189: the ASCII printer and parser must round-trip pedestal formulas; it broke unnoticed
# (AtMostOne, fixed in 01a3e40) while this test was outside the gate.
step "5g. ASCII printer/parser round-trip (#8189)" &&
if python3 -B -m unittest discover -s "${REPO}/tests" -p test_ansii_parser.py > "${TMP}/ansii.log" 2>&1; then ok; else bad "${TMP}/ansii.log"; fi

step "5i. Hilbert combinators in isolation" &&
if python3 -B -m unittest discover -s "${REPO}/tests" -p test_commented_blocks_audit.py > "${TMP}/cblocks.log" 2>&1; then ok; else bad "${TMP}/cblocks.log"; fi

# [WHY] #8189: tests that ran outside every gate and broke unnoticed (stale constructors, load
# lists, counts). Fast ones run here; slow ones in step 7 (--full).
# Never drop a test from these lists to get past a failure; fix it or ask the operator.
# [WHY] One test on a line: two branches that each add a test to the same long line are a merge conflict.
FAST_TESTS="
  test_check_changes
  test_book_citations
  test_formula_names
  test_head_comments
  test_how_i_know
  test_linked_comments
  test_rule_comments
  test_program_layout
  test_shared_names
  test_theory_names
  test_primitive_symbols
  test_pedestals_decoupled
  test_entry_numbers
  test_file_syntaxes
  test_codec
  test_pedestal_ml
  test_open_references
  test_nbgt_pedestal
  test_nbgt_reader
  test_mktds_pedestal
  test_base_pedestal
  test_base_reader
  test_odl_compiler
  test_cakeml_compatibility
  test_cakeml_subset
  test_polyml
  test_dunaev_pairs_algebra
  test_lcf_kernel_soundness
  test_nbg_advanced_programs
  test_proof_expressions
  test_proof_expressions_in_pedestal
  test_nbg_definitions
  test_nbg_theory_files
  test_nbg_pedestal_soundness_bounds
  test_nbg_quat_ext
  test_publish_pages
  test_proof_words
  test_publish_pdfs
test_write_reports
  test_report_consistency
  test_run_progress
  test_site_run
  test_run_ml_safe
  test_skipped_tests
  test_cost_page
  test_snapshot
  test_soundness_audit
  test_step_memory
  test_changed_checks
  test_long_proofs
  test_base_checker_correct
  test_nbgt_checker_correct
  test_mktd3_checker_correct
  test_mktd2_checker_correct
  test_mktds_checker_correct
  test_mktd1a_checker_correct
  test_unused_names
  test_libraries
  test_mktds_theory_files
  test_theorem_lookup
  test_two_variants_and_bridge
  test_verified_theorems
  test_obt_labels
  test_obt_extract
  test_sml_to_obt
  test_obt_run
  test_obt_warnings
  test_obt_termination
  test_theory_files
  test_admissible
  test_theory_notation
  test_theory_arguments
  test_defining_axioms
  test_sign_links
  test_outline_pdfs
  test_outline_parts
  test_outline_standalone
  test_outline_order
  test_notation_links
  test_library_outlines
  test_statement_lines
  test_library_chapters
  test_type_sections
  test_statement_sizes
"
SLOW_TESTS="
  test_obt
  test_base_rocq
  test_base_checker
  test_mktd3_checker
  test_mktd2_checker
  test_mktd1a_checker
  test_nbgt_checker
  test_mktds_checker
  test_mktds_library_checker
  test_hol_definitions
  test_file_commands
  test_examples_compile
  test_true_vs_false_mk_statements
  test_obt_type_checker_obt
  test_obt_type_checker_verdicts
  test_obt_fixpoint
  test_obt_programs
  test_obt_extract_typed
  test_obt_cakeml
  test_obt_cakeml_bootstrap
  test_sml_modules
  test_mktd1_reader
  test_error_messages
  test_mktd1_session
  test_display_names
  test_proved_category
  test_theory_factory
"
# [WHY] The tests are independent processes that write to temporary directories only. Two run at a time where the
# memory allows it (the limit that also lets the gate run beside the export, which leaves 3300 MiB for the gate), else
# one. A machine of the cloud has no memory.max: its limit is its memory.
TEST_LANES=1
if [ "${MEMORY_LIMIT}" -ge 8589934592 ]; then TEST_LANES=2; fi
run_test() {  # run_test <test>: writes <test>.log and <test>.result (seconds, ok or FAILED)
  local t="$1" t0=${SECONDS} verdict=ok
  mark begin "${t}"
  (cd "${REPO}" && timeout 1200 python3 -B -m unittest discover -v -s tests -p "${t}.py" > "${TMP}/${t}.log" 2>&1) || verdict=FAILED
  [ "${verdict}" != ok ] || skips "${TMP}/${t}.log" || mark pass "${t}"
  echo "$(( SECONDS - t0 )) ${verdict}" > "${TMP}/${t}.result"
}
run_tests() {  # run_tests <log> <test>...: every test must pass; the log names the failures
  local log="$1" t spent verdict rc=0 wanted=(); shift
  for t in "$@"; do if unchanged "${t}"; then SKIPPED=$(( SKIPPED + 1 )); else wanted+=("${t}"); fi; done
  set -- "${wanted[@]}"
  : > "${log}"; : > "${log}.times"
  for t in "$@"; do rm -f "${TMP}/${t}.result"; done
  export REPO TMP; export -f run_test mark skips
  [ "$#" -eq 0 ] || printf '%s\n' "$@" | xargs -P "${TEST_LANES}" -I '{}' bash -c 'run_test "$1"' _ '{}'
  for t in "$@"; do
    spent="?"; verdict="FAILED"   # a test without a result did not run
    [ ! -f "${TMP}/${t}.result" ] || read -r spent verdict < "${TMP}/${t}.result"
    if [ "${verdict}" != ok ]; then
      echo "${t}" >> "${TMP}/failed-suites.txt"
      rc=1; { echo "== ${t}: FAILED"; tail -20 "${TMP}/${t}.log"; } >> "${log}"
    fi
    echo "    ${t} ${spent}s" >> "${log}.times"
  done
  return "${rc}"
}

# shellcheck disable=SC2086
step_always "5j. formerly ungated quick tests (#8189)"
if run_tests "${TMP}/fasttests.log" ${FAST_TESTS}; then ok; else bad "${TMP}/fasttests.log"; fi
cat "${TMP}/fasttests.log.times"

# [WHY] Step 6 is the only one that loads the whole MKTD1A library, so --changed has it too.
if [ "${MODE}" != fast ]; then
  cat > "${TMP}/full.ML" <<'SML'
use "../tests/sml_slices/slice_t_guarded_definitions.ML";
use "../examples/guarded_definitions.ML";
use "../tests/discouraged_usage.ML";
use "../tests/ordered_pairs.ML";
use "../tests/formula_lists.ML";
use "../tests/recursion_without_choice.ML";
val libraryNames = Thm.named_theorems ();
use "experiments/mktd1_proof_codes.ML";   (* D1 of plan 10 for thm_eq_refl, the smallest case *)
(* #8220: every named theorem re-derives to the statement stored under its name.
   [WHY] The experiment deletes the proofs of its own facts after checking them (GitHub #111); the library deletes none. *)
val _ = let val ns = Thm.named_theorems ()
            val released = List.filter (fn n => (ignore (Thm.named_theorem n); false)
                                          handle excErr m => String.isSuffix "was checked and released" m) ns
            fun mem l n = List.exists (fn m => m = n) l
            fun ok n = if mem released n then not (mem libraryNames n)
                       else let val th = Thm.named_theorem n
                            in Thm.derive (Thm.prf th) = Thm.Stmt_Expression th end
        in case List.filter (not o ok) ns of
               [] => print ("named theorems re-derived: " ^ Int.toString (length ns - length released) ^ "\nnamed theorems not re-derived, because "
                            ^ "their proofs were released: " ^ Int.toString (length released) ^ String.concat (List.map (fn n => " " ^ n) released) ^ "\n")
             | bad => print ("named theorems FAILED: " ^ String.concatWith " " bad ^ "\n")
        end;
SML
  # OBELISK_ALL_CONGRUENCE=1: the library builds congruence lemmas only on demand; the gate
  # also derives the congruence of every plain definition (mktd1/library/def_generators_apply.ML).
  # tools/libraries.py loads the library, with --changed only what a change can affect, then the entries and full.ML.
  step "6. MKTD1A full library and guarded definition proofs (slow)" &&
  if timeout 900 python3 "${REPO}/tools/libraries.py" run mktd1 "${TMP}/full.ML" > "${TMP}/all.log" 2>&1 \
     && grep -q "definitional congruence theorems generated and verified" "${TMP}/all.log" \
     && all_passed slice_t "${TMP}/all.log" \
     && grep -q "^guarded_definitions example: passed" "${TMP}/all.log" \
     && grep -q "^discouraged_usage: OK" "${TMP}/all.log" \
     && grep -q "^ordered_pairs: OK" "${TMP}/all.log" \
     && grep -q "^formula_lists: OK" "${TMP}/all.log" \
     && grep -q "^recursion_without_choice: OK" "${TMP}/all.log" \
     && grep -q "^#  done: " "${TMP}/all.log" \
     && grep -q "^named theorems re-derived: " "${TMP}/all.log"; then ok; grep "^named theorems " "${TMP}/all.log" | sed 's/^/    /'; else bad "${TMP}/all.log"; fi
fi
if [ "${MODE}" = "--full" ]; then
  # [WHY] (2026-12-31) The slow tests took 38 of the 61 minutes of the first complete run. They need up to 3300 MB each, and the
  # export has ended by then, so a machine of the cloud has room for three.
  if [ "${CLAUDE_CODE_REMOTE:-}" = true ] && [ "${MEMORY_LIMIT}" -ge 15032385536 ]; then TEST_LANES=3; fi
  step_always "7. formerly ungated slow tests (#8189)"
  # shellcheck disable=SC2086
  if run_tests "${TMP}/slowtests.log" ${SLOW_TESTS}; then ok; else bad "${TMP}/slowtests.log"; fi
  cat "${TMP}/slowtests.log.times"
fi

# [WHY] A step that began and has no result has not run: that must never look like a pass.
awk -F '\t' 'NF == 1 { begun[$1] = 1 } NF == 3 { delete begun[$1] } END { for (t in begun) { print "no result: " t; bad = 1 } exit bad }' \
  "${TMP}/progress.log" || FAILED=1
python3 "${REPO}/tools/step_memory.py" record "${TMP}" "${MODE}" "${REASON}" || echo "the step memory was not written"
rm -f "${TMP}/trace"
[ "${MODE}" != --changed ] || echo "${SKIPPED} steps and tests skipped: nothing that they read has changed since they passed"
# fasttests.log and slowtests.log repeat the ends of other logs
find "${TMP}" -maxdepth 1 -name '*.log' ! -name fasttests.log ! -name slowtests.log \
  -exec python3 "${REPO}/tools/skipped_tests.py" {} + > "${TMP}/not_run.txt" || FAILED=1
NOT_RUN=""
if [ -s "${TMP}/not_run.txt" ]; then
  echo "These tests skipped themselves. They are not counted as passed and not remembered; they do not fail the gate:"
  cat "${TMP}/not_run.txt"
  NOT_RUN=", except $(wc -l < "${TMP}/not_run.txt") tests that did not run (above)"
fi
if [ "${FAILED}" -eq 0 ] && [ "${MODE}" = --changed ]; then echo "CHANGED STEPS PASSED${NOT_RUN}"; exit 0; fi
if [ "${FAILED}" -eq 0 ]; then
  python3 "${REPO}/tools/pedestal_pass.py" finish "${TMP}/sources.json" \
    --mode "$([ "${MODE}" = "--full" ] && echo full || echo fast)" || exit 1
  echo "ALL PASSED${NOT_RUN} -> build/PEDESTAL_PASS.json"
  exit 0
fi
if [ -s "${TMP}/failed-suites.txt" ]; then
  echo "Failed regression suites:"
  cat "${TMP}/failed-suites.txt"
fi
echo "VERIFICATION FAILED (logs: ${TMP})"
exit 1
