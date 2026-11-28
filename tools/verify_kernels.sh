#!/usr/bin/env bash
# set_theory_prover/tools/verify_kernels.sh -- one-command kernel verification (GitLab #8082).
#
# The local GitLab server has no CI runners, so this script is the gate to run before
# committing kernel changes or regenerating obeliskproofassistant.github.io/generated/.
#
#   bash tools/verify_kernels.sh          # fast mode, about 1 minute (fits the 2-minute policy)
#   bash tools/verify_kernels.sh --full   # + full MKTD1 load (about 6-7 min); run detached:
#       nohup bash tools/verify_kernels.sh --full > /tmp/verify.log 2>&1 &
#
# Fast mode:
#   1. MKTD1 kernel layers 00-07 compile, with the sealed Thm (structure ThmWithPrf :> THM_KERNEL)
#   2. negative test: forging (stmt, prf) : Thm must be a type error
#  2c. negative test: a formula bound as a Prf must be a type error
#  2b. negative test: new_general_definition with body FBot outside the kernel allowlist
#   3. MKTD2 chain loads: all theorem records, context well-formedness, eliminable postulates,
#      nbg_compiler, variant_bridge
#   3b. MKTD2 assistant (higher_order_assistant.ML): .nbg programs, bridge, TProp cross-check
#   4. MKTD2 formation-rule slice (tests/sml_slices/slice_e_mktd2_formation_rules.ML)
#   5. docs/MKTD2_AXIOM_FOOTPRINT.txt is up to date with the sources
#  4g. proof-term slice (tests/sml_slices/slice_k_proof_terms.ML)
#  4h/4i. regressions of the external soundness report 2026-11-28 (slices l, m)
#  4j. second soundness audit 2026-11-28: attacks of the same kinds (slice n)
# Full mode additionally loads program/newchecker/all.ML (every MKTD1 entry and proof; it runs
# EntryProofs.check_all, which checks the proof term of every catalog entry).
#
# On success writes build/KERNEL_PASS.json {commit, dirty, date, mode}.  Exit status 0 = pass.

set -u
REPO="$(cd "$(dirname "$0")/.." && pwd)"
PROG="${REPO}/program"
MODE="${1:-fast}"
TMP="$(mktemp -d)"
trap 'rm -rf "${TMP}"' EXIT
FAILED=0
step() { printf '%-62s' "$1"; }
ok()   { echo "PASS"; }
bad()  { echo "FAIL"; FAILED=1; [ -n "${1:-}" ] && sed 's/^/    /' "$1" | tail -15; }

# 1. kernel layers 00-07
step "1. MKTD1 kernel layers 00-07 compile (sealed Thm)"
for i in 00_preamble 01_core_ast 02_globvars 03_printers 04_subst 05_rules 06_definitions 07_theorems; do
  echo "val _ = PolyML.use \"newchecker/${i}.ML\";"
done > "${TMP}/k07.ML"
if (cd "${PROG}" && timeout 110 poly -q --maxheap 2000 --use "${TMP}/k07.ML" </dev/null > "${TMP}/k07.log" 2>&1) \
   && grep -q "^structure ThmWithPrf: THM_KERNEL" "${TMP}/k07.log"; then ok; else bad "${TMP}/k07.log"; fi

# 2. forging must fail
step "2. forging (stmt, prf) : Thm is rejected"
cp "${TMP}/k07.ML" "${TMP}/forge.ML"
echo 'val forged : Thm = (Thm.Stmt_Expression (Thm.A13 (Ctx_EQuote (XCtx []))), Thm.prf (Thm.A13 (Ctx_EQuote (XCtx []))));' >> "${TMP}/forge.ML"
if (cd "${PROG}" && timeout 110 poly -q --maxheap 2000 --use "${TMP}/forge.ML" </dev/null > "${TMP}/forge.log" 2>&1); then
  bad "${TMP}/forge.log"
elif grep -q "Pattern and expression have incompatible types" "${TMP}/forge.log"; then ok; else bad "${TMP}/forge.log"; fi

# 2b. an unchecked closed body (FBot) must not become a kernel definition
step "2b. new_general_definition outside the allowlist is rejected"
cp "${TMP}/k07.ML" "${TMP}/gdef.ML"
cat >> "${TMP}/gdef.ML" <<'EOF2'
val _ = (KernelDefinitions.new_general_definition
           {name = "ForgedFalse", bound_vars = [], body = fn _ => Bot};
         print "GDEF_ACCEPTED\n")
        handle KernelDefinitions.KernelDefinitionError m => print ("GDEF_REJECTED " ^ m ^ "\n");
EOF2
(cd "${PROG}" && timeout 110 poly -q --maxheap 2000 --use "${TMP}/gdef.ML" </dev/null > "${TMP}/gdef.log" 2>&1)
if grep -q "GDEF_REJECTED.*allowlist" "${TMP}/gdef.log"; then ok; else bad "${TMP}/gdef.log"; fi

# 2c. a formula is not a proof: binding one as a Prf must be a type error (2026-11-28: the
#     site showed the formula constructor "TpProper (X)" as the proof term of 3.03)
step "2c. a formula in place of a proof term is a type error"
cp "${TMP}/k07.ML" "${TMP}/notprf.ML"
echo 'val not_a_proof : Prf = EInject (HP (TpProper (EVar GlobVar.vK)));' >> "${TMP}/notprf.ML"
if (cd "${PROG}" && timeout 110 poly -q --maxheap 2000 --use "${TMP}/notprf.ML" </dev/null > "${TMP}/notprf.log" 2>&1); then
  bad "${TMP}/notprf.log"
elif grep -q "Pattern and expression have incompatible types" "${TMP}/notprf.log"; then ok; else bad "${TMP}/notprf.log"; fi

# 3. MKTD2 chain
step "3. MKTD2 chain (all records, context, postulates, bridge)"
cat > "${TMP}/m2.ML" <<'EOF'
use "dependent_syntax.ML"; use "dependent_eval.ML"; use "dependent_typechecker.ML";
use "verified_theorems.ML"; use "nbg_compiler.ML"; use "variant_bridge.ML";
use "demo_types.ML";
val _ = case DemoTypes.illTypedStatements VerifiedTheorems.globalTheoremContext of
          [] => print "DEMO_TYPES_OK\n"
        | bad => raise Fail ("demo_types.ML statements are not propositions: " ^ String.concatWith "; " bad);
EOF
if (cd "${PROG}" && timeout 110 poly -q --maxheap 1500 --use "${TMP}/m2.ML" </dev/null > "${TMP}/m2.log" 2>&1) && grep -q DEMO_TYPES_OK "${TMP}/m2.log"; then ok; else bad "${TMP}/m2.log"; fi

# 3b. MKTD2 assistant: .nbg programs, bridge proof programs and the cross-check of every
#     bridged statement as a well-formed TProp (it failed 143/146 unnoticed until 2026-11-24,
#     because no gate step ran it).
step "3b. MKTD2 assistant (.nbg, bridge, elaboration)"
if (cd "${REPO}" && timeout 110 poly -q --maxheap 1500 --use variants/variant2_higher_order/higher_order_assistant.ML </dev/null > "${TMP}/ho.log" 2>&1) \
   && ! grep -q "^\[FAIL\]" "${TMP}/ho.log" && grep -q "Cross-checked .* well-formed TProp" "${TMP}/ho.log"; then ok; else bad "${TMP}/ho.log"; fi

# 4. formation-rule slice
step "4. MKTD2 formation-rule slice"
if (cd "${REPO}" && timeout 60 poly -q --use tests/sml_slices/slice_e_mktd2_formation_rules.ML </dev/null > "${TMP}/e.log" 2>&1) \
   && grep -q "slice_e: 22/22 passed" "${TMP}/e.log"; then ok; else bad "${TMP}/e.log"; fi

# 4b. MKTD1 reflection-rule & Fm0 stratification slice (#8090)
step "4b. MKTD1 reflection-rule & Fm0 stratification slice"
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_f_reflection_rules.ML </dev/null > "${TMP}/f.log" 2>&1) \
   && grep -q "slice_f: 10/10 passed" "${TMP}/f.log"; then ok; else bad "${TMP}/f.log"; fi

# 4c. Carry-over audit slice (#8091)
step "4c. Carry-over audit slice (#8091)"
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_g_carryover_audit.ML </dev/null > "${TMP}/g.log" 2>&1) \
   && grep -q "slice_g: 7/7 passed" "${TMP}/g.log"; then ok; else bad "${TMP}/g.log"; fi

# 5. footprint report up to date
step "4d. MKTD1 adversarial slice (audit 2026-11-26)"
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_h_adversarial.ML </dev/null > "${TMP}/h.log" 2>&1) \
   && grep -q "^slice_h: \([0-9]*\)/\1 passed" "${TMP}/h.log"; then ok; else bad "${TMP}/h.log"; fi

step "4e. MKTD1 substitution properties, every binder kind"
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_i_subst_properties.ML </dev/null > "${TMP}/i.log" 2>&1) \
   && grep -q "^slice_i: \([0-9]*\)/\1 passed" "${TMP}/i.log"; then ok; else bad "${TMP}/i.log"; fi

step "4f. MKTD2 adversarial slice (audit 2026-11-26, TKT-024)"
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_j_mktd2_adversarial.ML </dev/null > "${TMP}/j.log" 2>&1) \
   && grep -q "^slice_j: \([0-9]*\)/\1 passed" "${TMP}/j.log"; then ok; else bad "${TMP}/j.log"; fi

step "4g. proof terms are proof terms (typed Prf, derive, every definition)"
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_k_proof_terms.ML </dev/null > "${TMP}/k.log" 2>&1) \
   && grep -q "^slice_k: \([0-9]*\)/\1 passed" "${TMP}/k.log"; then ok; else bad "${TMP}/k.log"; fi

step "4h. external soundness report 2026-11-28, MKTD1 (#8109)"
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_l_soundness_report.ML </dev/null > "${TMP}/l.log" 2>&1) \
   && grep -q "^slice_l: \([0-9]*\)/\1 passed" "${TMP}/l.log"; then ok; else bad "${TMP}/l.log"; fi

step "4i. external soundness report 2026-11-28, MKTD2 alpha (#8110)"
if (cd "${REPO}" && timeout 90 poly -q --maxheap 1500 --use tests/sml_slices/slice_m_mktd2_alpha.ML </dev/null > "${TMP}/m.log" 2>&1) \
   && grep -q "^slice_m: \([0-9]*\)/\1 passed" "${TMP}/m.log"; then ok; else bad "${TMP}/m.log"; fi

step "4j. second soundness audit 2026-11-28, MKTD1 (slice n)"
if (cd "${REPO}" && timeout 90 poly -q --maxheap 2000 --use tests/sml_slices/slice_n_audit_2026_11_28.ML </dev/null > "${TMP}/n.log" 2>&1) \
   && grep -q "^slice_n: \([0-9]*\)/\1 passed" "${TMP}/n.log"; then ok; else bad "${TMP}/n.log"; fi

step "5. docs/MKTD2_AXIOM_FOOTPRINT.txt up to date"
cp "${REPO}/docs/MKTD2_AXIOM_FOOTPRINT.txt" "${TMP}/fp_before.txt"
if (cd "${REPO}" && timeout 110 poly -q --maxheap 1500 --use tools/mktd2_axiom_footprint.ML </dev/null > "${TMP}/fp.log" 2>&1) \
   && cmp -s "${TMP}/fp_before.txt" "${REPO}/docs/MKTD2_AXIOM_FOOTPRINT.txt"; then ok
else
  bad "${TMP}/fp.log"; echo "    (report regenerated; review and commit docs/MKTD2_AXIOM_FOOTPRINT.txt)"
fi

step "5b. symbol registry cites only existing kernel names"
if python3 "${REPO}/tools/check_symbol_ctors.py" > "${TMP}/ctors.log" 2>&1; then ok; else bad "${TMP}/ctors.log"; fi

# full mode: whole MKTD1 entry registry
if [ "${MODE}" = "--full" ]; then
  step "6. MKTD1 full load newchecker/all.ML (slow)"
  if (cd "${PROG}" && timeout 900 poly -q --maxheap 3300 --use newchecker/all.ML </dev/null > "${TMP}/all.log" 2>&1) \
     && grep -q "^structure NewChecker" "${TMP}/all.log"; then ok; else bad "${TMP}/all.log"; fi
fi

if [ "${FAILED}" -eq 0 ]; then
  mkdir -p "${REPO}/build"
  dirty=false; [ -n "$(git -C "${REPO}" status --porcelain -- program tests)" ] && dirty=true
  printf '{"commit": "%s", "dirty": %s, "date": "%s", "mode": "%s"}\n' \
    "$(git -C "${REPO}" rev-parse --short HEAD)" "${dirty}" "$(date -u +%Y-%m-%dT%H:%M:%SZ)" \
    "$([ "${MODE}" = "--full" ] && echo full || echo fast)" > "${REPO}/build/KERNEL_PASS.json"
  echo "ALL PASSED -> build/KERNEL_PASS.json"
  exit 0
fi
echo "VERIFICATION FAILED"
exit 1
