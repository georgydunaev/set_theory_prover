#!/usr/bin/env python3
"""
Unit test suite verifying NBGOrders (program/mktd3/nbg/nbg_orders.ML).
Created for TKT-041, TKT-042, and TKT-043.
Verifies Morse-Kelley class partial orders, strict partial orders, linear orders,
chains, upper/lower bounds, extremal elements, supremum, infimum, well-founded
relations, strict well-orderings, and initial segments with Dunaev Tagged Ordered Pairs.
"""

import os
import subprocess
import sys
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
sys.path.insert(0, os.path.join(REPO_DIR, "tools"))
import run_ml_safe


class TestNBGOrders(unittest.TestCase):
    def test_orders_in_polyml(self):
        poly_bin = run_ml_safe.get_poly_bin()
        self.assertIsNotNone(poly_bin, "Poly/ML binary not found")
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_functions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_relational_algebra.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_function_spaces.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_quotients.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_orders.ML')}";
        open NBGCompiler;
        open NBGTactics;
        open NBGFunctions;
        open NBGRelationalAlgebra;
        open NBGFunctionSpaces;
        open NBGQuotients;
        open NBGOrders;

        fun checkSR prf =
          let
            val ty = typeCheckWithTheory MK_Impredicative [] prf
            val nPrf = normalizeExpr prf
            val nTy = typeCheckWithTheory MK_Impredicative [] nPrf
          in
            if convType (ty, nTy) then () else raise Fail "Subject reduction failed"
          end;

        (* TKT-041 Partial Orders, Linear Orders, and Chains *)
        val _ = checkSR proofPartialOrderRelBetween;
        val _ = checkSR proofPartialOrderRefl;
        val _ = checkSR proofPartialOrderAntisym;
        val _ = checkSR proofPartialOrderTrans;
        val _ = checkSR proofStrictPartialOrderIrrefl;
        val _ = checkSR proofStrictPartialOrderTrans;
        val _ = checkSR proofStrictPartialOrderAsym;
        val _ = checkSR proofLinearOrderIsPartialOrder;
        val _ = checkSR proofLinearOrderTrichotomy;
        val _ = checkSR proofChainTotality;
        val _ = checkSR proofLinearOrderSubclassIsChain;

        (* TKT-042 Bounds and Extremal Elements *)
        val _ = checkSR proofLeastIsMinimal;
        val _ = checkSR proofGreatestIsMaximal;
        val _ = checkSR proofLeastUnique;
        val _ = checkSR proofGreatestUnique;
        val _ = checkSR proofSupremumUnique;
        val _ = checkSR proofInfimumUnique;
        val _ = checkSR proofGreatestIsSupremum;
        val _ = checkSR proofLeastIsInfimum;

        (* TKT-043 Well-Founded Relations and Well-Orders *)
        val _ = checkSR proofStrictMinInSubclass;
        val _ = checkSR proofStrictMinNotRel;
        val _ = checkSR proofWellOrderIsStrictLinear;
        val _ = checkSR proofWellOrderIsWellFounded;
        val _ = checkSR proofWellOrderNonEmptyHasMin;
        val _ = checkSR proofInitialSegmentMemberIntro;
        val _ = checkSR proofInitialSegmentMemberElim;
        val _ = checkSR proofInitialSegmentIsSubclass;
        val _ = checkSR proofInitialSegmentDownwardClosed;
        val _ = checkSR proofInitialSegmentIrreflSelf;
        val _ = checkSR proofInitialSegmentMonotone;

        (* Term builder sanity *)
        val po = isPartialOrderOn (FVar "A", FVar "R");
        val spo = isStrictPartialOrderOn (FVar "A", FVar "R");
        val lo = isLinearOrderOn (FVar "A", FVar "R");
        val slo = isStrictLinearOrderOn (FVar "A", FVar "R");
        val ch = isChainIn (FVar "A", FVar "R", FVar "C");
        val ub = isUpperBound (FVar "A", FVar "R", FVar "S", FVar "u");
        val lb = isLowerBound (FVar "A", FVar "R", FVar "S", FVar "l");
        val max_elem = isMaximalIn (FVar "R", FVar "S", FVar "m");
        val min_elem = isMinimalIn (FVar "R", FVar "S", FVar "m");
        val gr_elem = isGreatestIn (FVar "R", FVar "S", FVar "g");
        val ls_elem = isLeastIn (FVar "R", FVar "S", FVar "l");
        val sup_elem = isSupremum (FVar "A", FVar "R", FVar "S", FVar "sup");
        val inf_elem = isInfimum (FVar "A", FVar "R", FVar "S", FVar "inf");
        val s_min = isStrictMinimalIn (FVar "R", FVar "S", FVar "m");
        val wf = isWellFoundedOn (FVar "A", FVar "R");
        val wo = isWellOrderOn (FVar "A", FVar "R");
        val init_seg = mkInitialSegment (FVar "A", FVar "R", FVar "a0");

        val _ = print "NBG_ORDERS_VERIFIED_OK\\n";
        val _ = OS.Process.exit OS.Process.success;
        """
        env = os.environ.copy()
        env["LD_LIBRARY_PATH"] = "/tmp/polyml_extracted/usr/lib/x86_64-linux-gnu:" + env.get("LD_LIBRARY_PATH", "")
        res = subprocess.run(
            [poly_bin, "-q", "--error-exit"],
            input=sml_script,
            text=True,
            capture_output=True,
            timeout=100,
            cwd=REPO_DIR,
            env=env,
        )
        self.assertEqual(res.returncode, 0, f"Poly/ML failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("NBG_ORDERS_VERIFIED_OK", res.stdout)

    def test_obelisk_cli_verification(self):
        theorems_to_verify = [
            "proofPartialOrderRefl",
            "proofLinearOrderIsPartialOrder",
            "proofSupremumUnique",
            "proofWellOrderIsWellFounded",
            "proofInitialSegmentMonotone",
        ]
        for thm in theorems_to_verify:
            res = subprocess.run(
                ["python3", os.path.join(REPO_DIR, "obelisk_cli.py"), "verify", thm],
                capture_output=True,
                text=True,
                timeout=100,
                cwd=REPO_DIR,
            )
            self.assertEqual(res.returncode, 0, f"CLI verification failed for {thm}:\n{res.stdout}\n{res.stderr}")
            self.assertIn("subject reduction: PASS", res.stdout)

    def test_obelisk_cli_index_listing(self):
        res = subprocess.run(
            ["python3", os.path.join(REPO_DIR, "obelisk_cli.py"), "list"],
            capture_output=True,
            text=True,
            timeout=100,
            cwd=REPO_DIR,
        )
        self.assertEqual(res.returncode, 0, f"CLI list failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("proofPartialOrderAntisym", res.stdout)
        self.assertIn("proofStrictPartialOrderAsym", res.stdout)
        self.assertIn("proofLinearOrderIsPartialOrder", res.stdout)
        self.assertIn("proofSupremumUnique", res.stdout)
        self.assertIn("proofInfimumUnique", res.stdout)
        self.assertIn("proofWellOrderIsWellFounded", res.stdout)
        self.assertIn("proofInitialSegmentMonotone", res.stdout)


if __name__ == "__main__":
    unittest.main()
