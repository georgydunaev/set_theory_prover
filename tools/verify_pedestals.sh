#!/usr/bin/env bash
# set_theory_prover/tools/verify_pedestals.sh -- one-command pedestal verification (GitLab #8082).
#
# The local GitLab server has no CI runners, so this script is the gate to run before
# committing pedestal changes or regenerating obeliskproofassistant.github.io/generated/.
#
#   bash tools/verify_pedestals.sh --changed   # before a merge: only the steps that read a changed file
#   bash tools/verify_pedestals.sh             # every step of the standard gate
#   bash tools/verify_pedestals.sh --full --because "REASON"   # + step 6 always, + slow tests; else refused
#
# Which steps --changed repeats, and why full runs are refused: PROJECT.dev.md, "What runs again".
#
# Fast mode:
#   1. MKTD1A pedestal layers 00-07 compile, with the sealed Thm (structure ThmWithPrf :> THM_PEDESTAL)
#   2. negative test: making (stmt, prf) : Thm outside the pedestal must be a type error
#  2c. negative test: a formula bound as a Prf must be a type error
#  2d. negative test: the retired proof constructors PCheat_prf, PS1_prf, PHenkin_prf (D9) do not exist
#  2b. negative test: new_general_definition with body FBot outside the pedestal allowlist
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
      echo "Full runs have a schedule (PROJECT.dev.md, \"What runs again\"). Use --changed, or give a reason: --full --because \"REASON\"" >&2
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
ok()   { mark pass "${STEP%%.*}"; took PASS; echo "PASS"; }
# [WHY] A slice prints "slice_x: <passed>/<total> passed"; the gate requires passed = total
# without a hard-coded count.
all_passed() { awk -v s="$1:" '$1 == s { split($2, a, "/"); if (a[1] == a[2] && $3 == "passed") ok = 1 } END { exit !ok }' "$2"; }
bad()  { took FAIL; echo "FAIL"; FAILED=1; [ -n "${1:-}" ] && sed 's/^/    /' "$1" | tail -15; }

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

# 2b. an unchecked closed body (FBot) must not become a pedestal definition
cp "${TMP}/k07.ML" "${TMP}/gdef.ML"
cat >> "${TMP}/gdef.ML" <<'EOF2'
val _ = (PedestalDefinitions.new_general_definition
           {name = "ForgedFalse", bound_vars = [], body = fn _ => Bot};
         print "GDEF_ACCEPTED\n")
        handle PedestalDefinitions.PedestalDefinitionError m => print ("GDEF_REJECTED " ^ m ^ "\n");
EOF2
step "2b. new_general_definition outside the allowlist is rejected" &&
if (cd "${PROG}" && timeout 110 poly -q --maxheap 2000 --use "${TMP}/gdef.ML" </dev/null > "${TMP}/gdef.log" 2>&1);
   grep -q "GDEF_REJECTED.*allowlist" "${TMP}/gdef.log"; then ok; else bad "${TMP}/gdef.log"; fi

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
use "shared/libs/unicodedefs.ML"; use "shared/libs/system_names.ML"; use "mktd3/pedestal/dependent_syntax.ML"; use "mktd3/pedestal/dependent_substitution.ML"; use "mktd3/pedestal/dependent_reduction.ML"; use "mktd3/pedestal/dependent_definitions.ML"; use "mktd3/pedestal/dependent_eval.ML"; use "mktd3/pedestal/dependent_typechecker.ML";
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
step "4. MKTD3 formation-rule slice" &&
if (cd "${REPO}" && timeout 60 poly -q --use tests/sml_slices/slice_e_mktd3_formation_rules.ML </dev/null > "${TMP}/e.log" 2>&1) \
   && all_passed slice_e "${TMP}/e.log"; then ok; else bad "${TMP}/e.log"; fi

# 4b. MKTD1A reflection-rule & Fm0 stratification slice (#8090)
step "4b. MKTD1A reflection-rule & Fm0 stratification slice" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_f_reflection_rules.ML </dev/null > "${TMP}/f.log" 2>&1) \
   && all_passed slice_f "${TMP}/f.log"; then ok; else bad "${TMP}/f.log"; fi

# 4c. Carry-over audit slice (#8091)
step "4c. Carry-over audit slice (#8091)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_g_carryover_audit.ML </dev/null > "${TMP}/g.log" 2>&1) \
   && all_passed slice_g "${TMP}/g.log"; then ok; else bad "${TMP}/g.log"; fi

# 5. footprint report up to date
step "4d. MKTD1A slice of refused proofs (audit 2026-11-26)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_h_refusals.ML </dev/null > "${TMP}/h.log" 2>&1) \
   && all_passed slice_h "${TMP}/h.log"; then ok; else bad "${TMP}/h.log"; fi

cat > "${TMP}/closed_axioms.ML" <<'SML'
val _ = List.app PolyML.use (["shared/libs/node_memo.ML"] @
  List.map (fn f => "mktd1/pedestal/" ^ f ^ ".ML")
    ["00_preamble", "01_core_ast", "02_globvars", "03_printers", "04_subst", "05_rules", "06_definitions", "07_theorems"]
  @ ["mktd1/tactics/08_tactics.ML", "../tests/pedestal_closed_axioms.ML"]);
val _ = print "@@end\n";
SML
step "4d2. closed pedestal axioms and refused steps with Enc (tests/pedestal_closed_axioms.ML)" &&
if (cd "${PROG}" && timeout 120 poly -q --error-exit --maxheap 3300 --use "${TMP}/closed_axioms.ML" </dev/null > "${TMP}/closed_axioms.log" 2>&1) \
   && grep -q "^@@end" "${TMP}/closed_axioms.log" && ! grep -q "^@@FAIL" "${TMP}/closed_axioms.log"; then ok; else bad "${TMP}/closed_axioms.log"; fi

step "4e. MKTD1A substitution properties, every binder kind" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_i_subst_properties.ML </dev/null > "${TMP}/i.log" 2>&1) \
   && all_passed slice_i "${TMP}/i.log"; then ok; else bad "${TMP}/i.log"; fi

step "4f. MKTD3 slice of refused proofs (audit 2026-11-26, TKT-024)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_j_mktd3_refusals.ML </dev/null > "${TMP}/j.log" 2>&1) \
   && all_passed slice_j "${TMP}/j.log"; then ok; else bad "${TMP}/j.log"; fi

step "4g. proof terms are proof terms (typed Prf, derive, every definition)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_k_proof_terms.ML </dev/null > "${TMP}/k.log" 2>&1) \
   && all_passed slice_k "${TMP}/k.log"; then ok; else bad "${TMP}/k.log"; fi

step "4h. external soundness report 2026-11-28, MKTD1A (#8109)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_l_soundness_report.ML </dev/null > "${TMP}/l.log" 2>&1) \
   && all_passed slice_l "${TMP}/l.log"; then ok; else bad "${TMP}/l.log"; fi

step "4i. external soundness report 2026-11-28, MKTD3 alpha (#8110)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_m_mktd3_alpha.ML </dev/null > "${TMP}/m.log" 2>&1) \
   && all_passed slice_m "${TMP}/m.log"; then ok; else bad "${TMP}/m.log"; fi

step "4j. second soundness audit 2026-11-28, MKTD1A (slice n)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_n_audit_2026_11_28.ML </dev/null > "${TMP}/n.log" 2>&1) \
   && all_passed slice_n "${TMP}/n.log"; then ok; else bad "${TMP}/n.log"; fi

step "4k. definition identity and alias provenance (slice o)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_o_definition_identity.ML </dev/null > "${TMP}/o.log" 2>&1) \
   && all_passed slice_o "${TMP}/o.log"; then ok; else bad "${TMP}/o.log"; fi

step "4l. MKTD3 signature separation and binder contexts (slice p)" &&
if (cd "${REPO}" && timeout 60 poly -q --maxheap 1500 --use tests/sml_slices/slice_p_mktd3_contexts.ML </dev/null > "${TMP}/p.log" 2>&1) \
   && all_passed slice_p "${TMP}/p.log"; then ok; else bad "${TMP}/p.log"; fi

step "4m. exporter certificate integration regressions" &&
if python3 -B -m unittest discover -s "${REPO}/tests" -p test_export_pedestal_gate.py > "${TMP}/export.log" 2>&1; then ok
else bad "${TMP}/export.log"; fi

step "4n. immutable ordinary definition certificates (slice q)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_q_frozen_definitions.ML </dev/null > "${TMP}/q.log" 2>&1) \
   && all_passed slice_q "${TMP}/q.log"; then ok; else bad "${TMP}/q.log"; fi

step "4o. MKTD3 simultaneous definition instantiation (slice r)" &&
if (cd "${REPO}" && timeout 60 poly -q --maxheap 1500 --use tests/sml_slices/slice_r_mktd3_instantiation.ML </dev/null > "${TMP}/r.log" 2>&1) \
   && all_passed slice_r "${TMP}/r.log"; then ok; else bad "${TMP}/r.log"; fi

step "4p. MKTD3 class membership sethood guards (slice s)" &&
if (cd "${REPO}" && timeout 60 poly -q --maxheap 1500 --use tests/sml_slices/slice_s_mktd3_membership_guards.ML </dev/null > "${TMP}/s.log" 2>&1) \
   && all_passed slice_s "${TMP}/s.log"; then ok; else bad "${TMP}/s.log"; fi

step "4q. MKTD1A membership definition guards (slice u)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_u_membership_definitions.ML </dev/null > "${TMP}/u.log" 2>&1) \
   && all_passed slice_u "${TMP}/u.log"; then ok; else bad "${TMP}/u.log"; fi

step "4r. immutable pedestal equality (slice v)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_v_pedestal_equality.ML </dev/null > "${TMP}/v.log" 2>&1) \
   && all_passed slice_v "${TMP}/v.log"; then ok; else bad "${TMP}/v.log"; fi

step "4s. Peano report provenance and downloadable SML bundle" &&
if python3 -B -m unittest discover -s "${REPO}/tests" -p test_peano_export.py > "${TMP}/peano.log" 2>&1; then ok; else bad "${TMP}/peano.log"; fi

step "4t. shared NBG elaboration checks declared statements" &&
if (cd "${REPO}" && timeout 60 poly -q --maxheap 1500 --use tests/sml_slices/slice_w_proof_expression_to_pedestal.ML </dev/null > "${TMP}/w.log" 2>&1) \
   && all_passed slice_w "${TMP}/w.log"; then ok; else bad "${TMP}/w.log"; fi

step "4t2. MKTD3 proof expressions unfold as the pedestal does (slice ar, #8509)" &&
if (cd "${REPO}" && timeout 60 poly -q --maxheap 1500 --use tests/sml_slices/slice_ar_mktd3_unfolding.ML </dev/null > "${TMP}/ar.log" 2>&1) \
   && all_passed slice_ar "${TMP}/ar.log"; then ok; else bad "${TMP}/ar.log"; fi

step "4u. foundation elaboration and guarded power membership" &&
if (cd "${REPO}" && timeout 60 poly -q --maxheap 1500 --use tests/sml_slices/slice_x_nbg_foundation.ML </dev/null > "${TMP}/x.log" 2>&1) \
   && all_passed slice_x "${TMP}/x.log"; then ok; else bad "${TMP}/x.log"; fi

step "4v. MKTD1A defined binders and rule BinderDef (slice y)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_y_binder_definitions.ML </dev/null > "${TMP}/y.log" 2>&1) \
   && all_passed slice_y "${TMP}/y.log"; then ok; else bad "${TMP}/y.log"; fi

step "4w. MKTD1A core and extensions of each rule (slice z, #8114)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_z_core_marking.ML </dev/null > "${TMP}/z.log" 2>&1) \
   && all_passed slice_z "${TMP}/z.log"; then ok; else bad "${TMP}/z.log"; fi

step "4x. MKTD1A contexts are sets, D6 (slice aa, #8130)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_aa_contexts_as_sets.ML </dev/null > "${TMP}/aa.log" 2>&1) \
   && all_passed slice_aa "${TMP}/aa.log"; then ok; else bad "${TMP}/aa.log"; fi

step "4y. MKTD3 pair definition and evaluation limit, M1/M5 (slice ab, #8133, #8136)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_ab_mktd3_definitions_fuel.ML </dev/null > "${TMP}/ab.log" 2>&1) \
   && all_passed slice_ab "${TMP}/ab.log"; then ok; else bad "${TMP}/ab.log"; fi

step "4z. MKTD3 guarded domain and family values (slice ac)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_ac_mktd3_family_values.ML </dev/null > "${TMP}/ac.log" 2>&1) \
   && all_passed slice_ac "${TMP}/ac.log"; then ok; else bad "${TMP}/ac.log"; fi

step "4aa. MKTD3 literal computation and ODL source fidelity (slice ad)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_ad_mktd3_computation.ML </dev/null > "${TMP}/ad.log" 2>&1) \
   && all_passed slice_ad "${TMP}/ad.log"; then ok; else bad "${TMP}/ad.log"; fi

step "4ab. MKTD3 Prop transport and derived equality (slice ae)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_ae_mktd3_transport.ML </dev/null > "${TMP}/ae.log" 2>&1) \
   && all_passed slice_ae "${TMP}/ae.log"; then ok; else bad "${TMP}/ae.log"; fi

step "4ab3. MKTD3 symbol references resolve (tests/test_mktd3_references.ML; was ungated)" &&
if (cd "${REPO}/program" && timeout 90 poly -q --maxheap 1500 < ../tests/test_mktd3_references.ML > "${TMP}/m2ref.log" 2>&1) \
   && ! grep -qE '^Exception|error:' "${TMP}/m2ref.log"; then ok; else bad "${TMP}/m2ref.log"; fi

step "4ab2. MKTD3 W-types: formation, sup, wrec and its computation (slice ak, #8226)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_ak_mktd3_w_types.ML </dev/null > "${TMP}/ak.log" 2>&1) \
   && all_passed slice_ak "${TMP}/ak.log"; then ok; else bad "${TMP}/ak.log"; fi
step "4ab4. MKTD3 small types: SmallType n, smallness and one-way subsumption (slice ao, #8228)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_ao_small_types.ML </dev/null > "${TMP}/ao.log" 2>&1) \
   && all_passed slice_ao "${TMP}/ao.log"; then ok; else bad "${TMP}/ao.log"; fi

step "4ab5. Strict MKTD2 rules R1, R4, R5 (slice ap, #8231)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_ap_strict_mktd2.ML </dev/null > "${TMP}/ap.log" 2>&1) \
   && all_passed slice_ap "${TMP}/ap.log"; then ok; else bad "${TMP}/ap.log"; fi

step "4ab6. MKTD3 definitions of the .mktd3 files: refusals, both forms (slice aq, #8485)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_aq_mktd3_definitions.ML </dev/null > "${TMP}/aq.log" 2>&1) \
   && all_passed slice_aq "${TMP}/aq.log"; then ok; else bad "${TMP}/aq.log"; fi

# [WHY] step_always: a caller in a new file is what this looks for, and no remembered file tells of it.
step_always "4ab7. only the checker adds a definition (appendDefinition, #8485)"
grep -rl "appendDefinition" "${REPO}/program" "${REPO}/tools" --include=*.ML > "${TMP}/append.log"
if [ "$(wc -l < "${TMP}/append.log")" = 2 ]; then ok; else bad "${TMP}/append.log"; fi

step "4ac. ODL modules and arithmetic compiler bootstrap (slice af)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_af_odl_bootstrap.ML </dev/null > "${TMP}/af.log" 2>&1) \
   && all_passed slice_af "${TMP}/af.log"; then ok; else bad "${TMP}/af.log"; fi

step "4ad. full normalization, bounded conversion and witness inspection (slice ag)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_ag_mktd3_normalization.ML </dev/null > "${TMP}/ag.log" 2>&1) \
   && all_passed slice_ag "${TMP}/ag.log"; then ok; else bad "${TMP}/ag.log"; fi

step "4ae. native lists, bytecode and ODL proof checker (slice ah)" &&
if (cd "${REPO}" && timeout 180 poly -q --maxheap 1500 --use tests/sml_slices/slice_ah_lists_bootstrap.ML </dev/null > "${TMP}/ah.log" 2>&1) \
   && all_passed slice_ah "${TMP}/ah.log"; then ok; else bad "${TMP}/ah.log"; fi

step "4af. serialized ODL bytecode boundary" &&
if python3 -B -m unittest discover -s "${REPO}/tests" -p test_odl_bytecode.py > "${TMP}/bytecode.log" 2>&1; then ok; else bad "${TMP}/bytecode.log"; fi

step "4ag. fixed sums and dependent binary trees (slice ai)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_ai_sum_tree.ML </dev/null > "${TMP}/ai.log" 2>&1) \
   && all_passed slice_ai "${TMP}/ai.log"; then ok; else bad "${TMP}/ai.log"; fi

step "4ah. ODL and MKTD1A finite-proof correspondence (slice aj)" &&
if (cd "${REPO}" && timeout 180 poly -q --maxheap 1500 --use tests/sml_slices/slice_aj_typed_checker.ML </dev/null > "${TMP}/aj.log" 2>&1) \
   && all_passed slice_aj "${TMP}/aj.log"; then ok; else bad "${TMP}/aj.log"; fi

step "4ai. proof-producing ODL checker (slice ak)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_ak_certified_checker.ML </dev/null > "${TMP}/ak.log" 2>&1) \
   && all_passed slice_ak "${TMP}/ak.log"; then ok; else bad "${TMP}/ak.log"; fi

step "4aj. serialized proof boundary and resource failures" &&
if python3 -B -m unittest discover -s "${REPO}/tests" -p test_odl_proof.py > "${TMP}/proof.log" 2>&1; then ok; else bad "${TMP}/proof.log"; fi

step "4ak. transparent local definitions (slice al)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_al_transparent_let.ML </dev/null > "${TMP}/al.log" 2>&1) \
   && all_passed slice_al "${TMP}/al.log"; then ok; else bad "${TMP}/al.log"; fi

step "4al. checked compiler stack invariant (slice am)" &&
if (cd "${REPO}" && timeout 180 poly -q --maxheap 1500 --use tests/sml_slices/slice_am_certified_compiler.ML </dev/null > "${TMP}/am.log" 2>&1) \
   && all_passed slice_am "${TMP}/am.log"; then ok; else bad "${TMP}/am.log"; fi

step "4am. ODL reporting and execution share source semantics (slice an)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_an_odl_facade.ML </dev/null > "${TMP}/an.log" 2>&1) \
   && all_passed slice_an "${TMP}/an.log"; then ok; else bad "${TMP}/an.log"; fi

step "4an. MKTD1A rules of the connectives of lists and left rules (slice ao, #8125)" &&
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_ao_left_rules.ML </dev/null > "${TMP}/ao.log" 2>&1) \
   && grep -q "^slice_ao: OK" "${TMP}/ao.log"; then ok; else bad "${TMP}/ao.log"; fi

# [WHY] A stale generated report is not a defect. The gate regenerates the
# reports; the detached run commits docs/generated/ (tools/regen_site_detached.sh).
step "5. regenerate docs/generated/MKTD3_AXIOM_FOOTPRINT.txt" &&
if (cd "${REPO}" && timeout 110 poly -q --maxheap 1500 --use tools/mktd3_axiom_footprint.ML </dev/null > "${TMP}/fp.log" 2>&1); then ok
else bad "${TMP}/fp.log"; fi

step_always "5b. symbol registry cites only existing pedestal names"
if python3 "${REPO}/tools/check_symbol_ctors.py" > "${TMP}/ctors.log" 2>&1; then ok; else bad "${TMP}/ctors.log"; fi

# [WHY] One change in one file (AGENTS.md principle 7): characters only by name from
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

# [WHY] #8189: side conditions of the rules (free-for, not-free) are evaluated by the pedestal layers
# up to 08_tactics.ML; this test loads them and was outside the gate.
step "5h. side-condition evaluator (#8189)" &&
if python3 -B -m unittest discover -s "${REPO}/tests" -p test_side_condition_evaluator.py > "${TMP}/sidecond.log" 2>&1; then ok; else bad "${TMP}/sidecond.log"; fi

step "5i. Hilbert combinators in isolation" &&
if python3 -B -m unittest discover -s "${REPO}/tests" -p test_commented_blocks_audit.py > "${TMP}/cblocks.log" 2>&1; then ok; else bad "${TMP}/cblocks.log"; fi

# [WHY] #8189: tests that ran outside every gate and broke unnoticed (stale constructors, load
# lists, counts). Fast ones run here; slow ones in step 7 (--full).
# Never drop a test from these lists to get past a failure; fix it or ask the operator.
FAST_TESTS="test_book_citations test_formula_names test_linked_comments test_program_layout test_pedestals_decoupled test_entry_numbers test_file_syntaxes test_codec test_pedestal_ml test_nbgt_pedestal test_mktds_pedestal test_base_pedestal test_odl_compiler test_cakeml_compatibility test_cakeml_subset test_polyml test_dunaev_pairs_algebra
  test_lcf_kernel_soundness test_nbg_advanced_programs
  test_nbg_choice_theorems test_proof_expressions test_proof_expressions_in_pedestal test_nbg_definitions test_nbg_functions test_nbg_pedestal_soundness_bounds
  test_nbg_limitation_of_size test_nbg_ordinal_properties test_nbg_power_theorems test_nbg_quat_ext
  test_nbg_regularity test_nbg_set_algebra test_publish_pages test_report_consistency test_run_progress
  test_run_ml_safe test_cost_page test_soundness_audit test_step_memory test_theorem_lookup test_two_variants_and_bridge test_verified_theorems
  test_obt_labels test_obt_extract test_obt_run test_obt_warnings test_obt_termination test_theory_files test_outline_pdfs test_outline_order test_type_sections test_statement_sizes"
SLOW_TESTS="test_obt test_base_rocq test_hol_definitions test_nbg_function_spaces test_nbg_orders
  test_nbg_ordinals test_nbg_quotients test_nbg_relational_algebra test_file_commands test_examples_compile
  test_true_vs_false_mk_statements
  test_obt_type_checker_obt test_obt_type_checker_verdicts test_obt_fixpoint test_obt_programs test_obt_extract_typed test_obt_cakeml test_sml_modules
  test_mktd1_reader test_display_names test_proved_category test_theory_factory"
# [WHY] The tests are independent processes that write to temporary directories only. Two run at a time where the
# memory allows it (the limit that also lets the gate run beside the export, which leaves 3300 MiB for the gate), else
# one. A machine of the cloud has no memory.max: its limit is its memory.
TEST_LANES=1
MEMORY_LIMIT="$(cat /sys/fs/cgroup/memory.max 2>/dev/null || echo max)"
[ "${MEMORY_LIMIT}" != max ] || MEMORY_LIMIT=$(( $(awk '/^MemTotal:/ {print $2}' /proc/meminfo) * 1024 ))
if [ "${MEMORY_LIMIT}" -ge 8589934592 ]; then TEST_LANES=2; fi
run_test() {  # run_test <test>: writes <test>.log and <test>.result (seconds, ok or FAILED)
  local t="$1" t0=${SECONDS} verdict=ok
  mark begin "${t}"
  (cd "${REPO}" && timeout 600 python3 -B -m unittest discover -s tests -p "${t}.py" > "${TMP}/${t}.log" 2>&1) || verdict=FAILED
  [ "${verdict}" != ok ] || mark pass "${t}"
  echo "$(( SECONDS - t0 )) ${verdict}" > "${TMP}/${t}.result"
}
run_tests() {  # run_tests <log> <test>...: every test must pass; the log names the failures
  local log="$1" t spent verdict rc=0 wanted=(); shift
  for t in "$@"; do if unchanged "${t}"; then SKIPPED=$(( SKIPPED + 1 )); else wanted+=("${t}"); fi; done
  set -- "${wanted[@]}"
  : > "${log}"; : > "${log}.times"
  for t in "$@"; do rm -f "${TMP}/${t}.result"; done
  export REPO TMP; export -f run_test mark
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
use "mktd1/main/all.ML";
use "../tests/sml_slices/slice_t_guarded_definitions.ML";
use "../examples/guarded_definitions.ML";
use "../tests/discouraged_usage.ML";
use "../tests/ordered_pairs.ML";
use "../tests/formula_lists.ML";
use "../tests/recursion_without_choice.ML";
use "experiments/mktd1_proof_codes.ML";   (* D1 of plan 10 for thm_eq_refl, the smallest case *)
(* #8220: every named theorem re-derives to the statement stored under its name *)
val _ = let val ns = Thm.named_theorems ()
            fun ok n = let val th = Thm.named_theorem n
                       in Thm.derive (Thm.prf th) = Thm.Stmt_Expression th end
        in case List.filter (not o ok) ns of
               [] => print ("named theorems re-derived: " ^ Int.toString (length ns) ^ "\n")
             | bad => print ("named theorems FAILED: " ^ String.concatWith " " bad ^ "\n")
        end;
SML
  # OBELISK_ALL_CONGRUENCE=1: the library builds congruence lemmas only on demand; the gate
  # also derives the congruence of every plain definition (mktd1/library/def_generators_apply.ML).
  step "6. MKTD1A full library and guarded definition proofs (slow)" &&
  if (cd "${PROG}" && OBELISK_ALL_CONGRUENCE=1 timeout 900 poly -q --maxheap 3300 --use "${TMP}/full.ML" </dev/null > "${TMP}/all.log" 2>&1) \
     && grep -q "definitional congruence theorems generated and verified" "${TMP}/all.log" \
     && all_passed slice_t "${TMP}/all.log" \
     && grep -q "^guarded_definitions example: passed" "${TMP}/all.log" \
     && grep -q "^discouraged_usage: OK" "${TMP}/all.log" \
     && grep -q "^ordered_pairs: OK" "${TMP}/all.log" \
     && grep -q "^formula_lists: OK" "${TMP}/all.log" \
     && grep -q "^recursion_without_choice: OK" "${TMP}/all.log" \
     && grep -q "^#  done: " "${TMP}/all.log" \
     && grep -q "^named theorems re-derived: " "${TMP}/all.log"; then ok; else bad "${TMP}/all.log"; fi
fi
if [ "${MODE}" = "--full" ]; then
  # shellcheck disable=SC2086
  step_always "7. formerly ungated slow tests (#8189)"
  if run_tests "${TMP}/slowtests.log" ${SLOW_TESTS}; then ok; else bad "${TMP}/slowtests.log"; fi
  cat "${TMP}/slowtests.log.times"
fi

# [WHY] A step that began and has no result has not run: that must never look like a pass.
awk -F '\t' 'NF == 1 { begun[$1] = 1 } NF == 3 { delete begun[$1] } END { for (t in begun) { print "no result: " t; bad = 1 } exit bad }' \
  "${TMP}/progress.log" || FAILED=1
python3 "${REPO}/tools/step_memory.py" record "${TMP}" "${MODE}" "${REASON}" || echo "the step memory was not written"
rm -f "${TMP}/trace"
[ "${MODE}" != --changed ] || echo "${SKIPPED} steps and tests skipped: nothing that they read has changed since they passed"
if [ "${FAILED}" -eq 0 ] && [ "${MODE}" = --changed ]; then echo "CHANGED STEPS PASSED"; exit 0; fi
if [ "${FAILED}" -eq 0 ]; then
  python3 "${REPO}/tools/pedestal_pass.py" finish "${TMP}/sources.json" \
    --mode "$([ "${MODE}" = "--full" ] && echo full || echo fast)" || exit 1
  echo "ALL PASSED -> build/PEDESTAL_PASS.json"
  exit 0
fi
if [ -s "${TMP}/failed-suites.txt" ]; then
  echo "Failed regression suites:"
  cat "${TMP}/failed-suites.txt"
fi
echo "VERIFICATION FAILED (logs: ${TMP})"
exit 1
