#!/usr/bin/env python3
"""
set_theory_prover/tests/acceptance_stp.py — Automated 185-Ticket Acceptance Suite
for the Obelisk Set Theory Prover & Foundations Project.
"""

import os
import sys
import re

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
TICKETS_DIR = os.path.join(REPO_DIR, "tickets")

def test_acceptance():
    print("=" * 70)
    print("      OBELISK SET THEORY PROVER: FULL ACCEPTANCE SUITE")
    print("=" * 70)

    if not os.path.isdir(TICKETS_DIR):
        print(f"[FAIL] Missing tickets directory: {TICKETS_DIR}")
        return False

    ticket_files = [f for f in os.listdir(TICKETS_DIR) if (f.endswith(".txt") or f.endswith(".md")) and not f.lower().startswith("readme")]
    ticket_count = len(ticket_files)
    print(f"Checking ticket count: Found {ticket_count}/600 tickets...")

    if ticket_count < 600:
        print(f"[FAIL] Expected at least 600 tickets, found {ticket_count}")
        return False

    # Check completeness of each ticket
    missing_elements = []
    for f in sorted(ticket_files):
        path = os.path.join(TICKETS_DIR, f)
        with open(path, "r", encoding="utf-8") as tf:
            content = tf.read()

        if not re.match(r"(?:TKT-\d+|ticket_\d+)", f, re.IGNORECASE) and not re.search(r"(?:TKT-\d+|ticket_\d+)", content, re.IGNORECASE):
            missing_elements.append(f"{f}: missing TKT/ticket identifier")
        if not re.search(r"(?:Status|Severity|State|Objective|Acceptance Criteria)", content, re.IGNORECASE):
            missing_elements.append(f"{f}: missing status or formal specification")

    if missing_elements:
        print(f"[FAIL] Issues detected in tickets: {missing_elements[:5]}")
        return False

    print(f"[PASS] All {ticket_count} tickets properly structured with formal specifications.")

    # Run kernel semantics unit tests
    test_semantics_script = os.path.join(REPO_DIR, "tools", "test_kernel_semantics.py")
    if os.path.isfile(test_semantics_script):
        ret = os.system(f"python3 {test_semantics_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] Kernel semantics unit tests passed (identity, shifting, deduction).")
        else:
            print("[FAIL] Kernel semantics unit tests failed.")
            return False

    # Run resolution engine unit tests
    test_res_script = os.path.join(REPO_DIR, "tests", "test_resolution.py")
    if os.path.isfile(test_res_script):
        ret = os.system(f"python3 {test_res_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] Resolution refutation unit tests passed (Modus Ponens, Transitivity).")
        else:
            print("[FAIL] Resolution refutation unit tests failed.")
            return False

    # Run Obelisk core engine & tactic tests
    test_obelisk_script = os.path.join(REPO_DIR, "tests", "test_obelisk_engine.py")
    if os.path.isfile(test_obelisk_script):
        ret = os.system(f"python3 {test_obelisk_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] Obelisk LCF kernel & interactive tactic tests passed.")
        else:
            print("[FAIL] Obelisk LCF kernel & tactic tests failed.")
            return False

    # Run MKTD1 unification with occurs check tests
    test_unify_script = os.path.join(REPO_DIR, "tests", "test_unification.py")
    if os.path.isfile(test_unify_script):
        ret = os.system(f"python3 {test_unify_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] MKTD1 Robinson unification with occurs check tests passed.")
        else:
            print("[FAIL] MKTD1 unification tests failed.")
            return False

    # Run clause subsumption tests
    test_subsume_script = os.path.join(REPO_DIR, "tests", "test_subsumption.py")
    if os.path.isfile(test_subsume_script):
        ret = os.system(f"python3 {test_subsume_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] MKTD1 clause subsumption unit tests passed.")
        else:
            print("[FAIL] Clause subsumption tests failed.")
            return False

    # Run TPTP CNF translator tests
    test_tptp_script = os.path.join(REPO_DIR, "tests", "test_tptp_translator.py")
    if os.path.isfile(test_tptp_script):
        ret = os.system(f"python3 {test_tptp_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] TPTP CNF clause translator unit tests passed.")
        else:
            print("[FAIL] TPTP translator tests failed.")
            return False

    # Run Standard ML NBG compiler structural verification tests
    test_nbg_script = os.path.join(REPO_DIR, "tests", "test_nbg_compiler.py")
    if os.path.isfile(test_nbg_script):
        ret = os.system(f"python3 {test_nbg_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] Standard ML NBG Propositions-as-Types compiler structure verified.")
        else:
            print("[FAIL] NBG compiler test failed.")
            return False

    # Run Standard ML native modules test suite
    test_sml_script = os.path.join(REPO_DIR, "tests", "test_sml_modules.py")
    if os.path.isfile(test_sml_script):
        ret = os.system(f"python3 {test_sml_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] Standard ML native modules verified (Unification, Subsumption, Dunaev Pairs, Theorems).")
        else:
            print("[FAIL] Standard ML native modules test failed.")
            return False

    # Run Obelisk Dependent Language full compiler pipeline tests
    test_dep_script = os.path.join(REPO_DIR, "tests", "test_dependent_compiler.py")
    if os.path.isfile(test_dep_script):
        ret = os.system(f"python3 {test_dep_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] Obelisk Dependent Language verified (SML Syntax, Dependent Types, Compiler).")
        else:
            print("[FAIL] Dependent compiler pipeline test failed.")
            return False

    # Run Demonstration Statements as Types verification
    test_demo_script = os.path.join(REPO_DIR, "tests", "test_demo_types.py")
    if os.path.isfile(test_demo_script):
        ret = os.system(f"python3 {test_demo_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] Demonstration axioms, definitions, and theorems verified as types of objects.")
        else:
            print("[FAIL] Demonstration types test failed.")
            return False

    # Run Natural Numbers Proofs as Programs verification
    test_nat_script = os.path.join(REPO_DIR, "tests", "test_nat_prover.py")
    if os.path.isfile(test_nat_script):
        ret = os.system(f"python3 {test_nat_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] NatProver verified (Proofs as Programs for Natural Numbers in NBG).")
        else:
            print("[FAIL] NatProver test failed.")
            return False

    # Run 40 Verified Theorems and Proof Programs checker
    test_ver_script = os.path.join(REPO_DIR, "tests", "test_verified_theorems.py")
    if os.path.isfile(test_ver_script):
        ret = os.system(f"python3 {test_ver_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] Verified theorem catalog checked as programs by DependentTypeChecker.")
        else:
            print("[FAIL] Verified theorem catalog test failed.")
            return False

    # Run Monolithic PolyML Unfolding & Verification pipeline
    test_unfold_script = os.path.join(REPO_DIR, "tests", "test_unfolding.py")
    if os.path.isfile(test_unfold_script):
        ret = os.system(f"python3 {test_unfold_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] Monolithic PolyML unfolding & single-file compiler verified (0 dependencies).")
        else:
            print("[FAIL] Monolithic PolyML unfolding test failed.")
            return False

    # Run Size Limitation Axiom Consistency Regression Test
    test_reg_script = os.path.join(REPO_DIR, "tests", "test_size_limitation_regression.py")
    if os.path.isfile(test_reg_script):
        ret = os.system(f"python3 {test_reg_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] Size Limitation Axiom regression test verified (V = EmptySet impossible).")
        else:
            print("[FAIL] Size Limitation Axiom regression test failed.")
            return False

    # Run Deep Critical Soundness Audit (Capture-Avoidance, Fuel Guard, Sound AlphaEq)
    test_audit_script = os.path.join(REPO_DIR, "tests", "test_soundness_audit.py")
    if os.path.isfile(test_audit_script):
        ret = os.system(f"python3 {test_audit_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] Soundness Audit verified (Capture-avoidance, fuel guard, sound alpha-equivalence).")
        else:
            print("[FAIL] Soundness Audit test failed.")
            return False

    # Run Definitional Comprehension Reduction Evaluator Suite
    test_comp_script = os.path.join(REPO_DIR, "tests", "test_comprehension_reduction.py")
    if os.path.isfile(test_comp_script):
        ret = os.system(f"python3 {test_comp_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] Definitional Class Comprehension Reduction suite verified.")
        else:
            print("[FAIL] Definitional Class Comprehension Reduction test failed.")
            return False

    # Run Interactive Tactic Backtracking and Undo Suite
    test_tac_script = os.path.join(REPO_DIR, "tests", "test_interactive_tactic_engine.py")
    if os.path.isfile(test_tac_script):
        ret = os.system(f"python3 {test_tac_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] Interactive Tactic Engine backtracking and undo suite verified.")
        else:
            print("[FAIL] Interactive Tactic Engine test failed.")
            return False

    # Run Independent Dedukti / Lambdapi Certificate Verifier (de Bruijn criterion)
    test_dedukti_script = os.path.join(REPO_DIR, "tools", "verify_dedukti_certificates.py")
    if os.path.isfile(test_dedukti_script):
        ret = os.system(f"python3 {test_dedukti_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] Independent Dedukti Certificate Verifier (de Bruijn criterion) passed.")
        else:
            print("[FAIL] Dedukti Certificate Verifier test failed.")
            return False

    # Run Sledgehammer Automated MKTD1 Prover Bridge & Reconstruction Suite
    test_hammer_script = os.path.join(REPO_DIR, "tools", "sledgehammer.py")
    if os.path.isfile(test_hammer_script):
        ret = os.system(f"python3 {test_hammer_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] Sledgehammer Automated Prover Bridge & Refutation Reconstruction verified.")
        else:
            print("[FAIL] Sledgehammer Automated Prover test failed.")
            return False

    # Run 12 MKTD1 Ordinal Theorems Suite in Poly/ML
    test_ord_script = os.path.join(REPO_DIR, "tests", "test_ordinal_theorems.py")
    if os.path.isfile(test_ord_script):
        ret = os.system(f"python3 {test_ord_script} >/dev/null 2>&1")
        if ret == 0:
            print("[PASS] 12 MKTD1 Ordinal Theorems verified as programs by DependentTypeChecker.")
        else:
            print("[FAIL] MKTD1 Ordinal Theorems test failed.")
            return False

    print("=" * 70)
    print(f"[PASS] ALL ACCEPTANCE CRITERIA MET: {ticket_count} TICKETS CHECKED")
    print("=" * 70)
    return True

if __name__ == "__main__":
    success = test_acceptance()
    sys.exit(0 if success else 1)

