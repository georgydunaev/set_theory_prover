#!/usr/bin/env python3
"""
Unit test suite verifying NBGOrders (program/nbg_orders.ML).
Created for TKT-041, TKT-042, and TKT-043.
Verifies Morse-Kelley class partial orders, strict partial orders, linear orders,
chains, upper/lower bounds, extremal elements, supremum, infimum, well-founded
relations, strict well-orderings, and initial segments with Dunaev Tagged Ordered Pairs.
"""

import os
import subprocess
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


class TestNBGOrders(unittest.TestCase):
    def test_orders_in_polyml(self):
        sml_script = f"""
        use "{os.path.join(PROGRAM_DIR, 'nbg_compiler.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_tactics.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_functions.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_relational_algebra.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_function_spaces.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_quotients.ML')}";
        use "{os.path.join(PROGRAM_DIR, 'nbg_orders.ML')}";
        open NBGCompiler;
        open NBGTactics;
        open NBGFunctions;
        open NBGRelationalAlgebra;
        open NBGFunctionSpaces;
        open NBGQuotients;
        open NBGOrders;

        (* TKT-041 Partial Orders, Linear Orders, and Chains *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofPartialOrderRelBetween;
        val _ = typeCheckWithTheory MK_Impredicative [] proofPartialOrderRefl;
        val _ = typeCheckWithTheory MK_Impredicative [] proofPartialOrderAntisym;
        val _ = typeCheckWithTheory MK_Impredicative [] proofPartialOrderTrans;
        val _ = typeCheckWithTheory MK_Impredicative [] proofStrictPartialOrderIrrefl;
        val _ = typeCheckWithTheory MK_Impredicative [] proofStrictPartialOrderTrans;
        val _ = typeCheckWithTheory MK_Impredicative [] proofStrictPartialOrderAsym;
        val _ = typeCheckWithTheory MK_Impredicative [] proofLinearOrderIsPartialOrder;
        val _ = typeCheckWithTheory MK_Impredicative [] proofLinearOrderTrichotomy;
        val _ = typeCheckWithTheory MK_Impredicative [] proofChainTotality;
        val _ = typeCheckWithTheory MK_Impredicative [] proofLinearOrderSubclassIsChain;

        (* TKT-042 Bounds and Extremal Elements *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofLeastIsMinimal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofGreatestIsMaximal;
        val _ = typeCheckWithTheory MK_Impredicative [] proofLeastUnique;
        val _ = typeCheckWithTheory MK_Impredicative [] proofGreatestUnique;
        val _ = typeCheckWithTheory MK_Impredicative [] proofSupremumUnique;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInfimumUnique;
        val _ = typeCheckWithTheory MK_Impredicative [] proofGreatestIsSupremum;
        val _ = typeCheckWithTheory MK_Impredicative [] proofLeastIsInfimum;

        (* TKT-043 Well-Founded Relations and Well-Orders *)
        val _ = typeCheckWithTheory MK_Impredicative [] proofStrictMinInSubclass;
        val _ = typeCheckWithTheory MK_Impredicative [] proofStrictMinNotRel;
        val _ = typeCheckWithTheory MK_Impredicative [] proofWellOrderIsStrictLinear;
        val _ = typeCheckWithTheory MK_Impredicative [] proofWellOrderIsWellFounded;
        val _ = typeCheckWithTheory MK_Impredicative [] proofWellOrderNonEmptyHasMin;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInitialSegmentMemberIntro;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInitialSegmentMemberElim;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInitialSegmentIsSubclass;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInitialSegmentDownwardClosed;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInitialSegmentIrreflSelf;
        val _ = typeCheckWithTheory MK_Impredicative [] proofInitialSegmentMonotone;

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
        res = subprocess.run(
            ["poly", "-q"],
            input=sml_script,
            text=True,
            capture_output=True,
            timeout=30,
            cwd=REPO_DIR,
        )
        self.assertEqual(res.returncode, 0, f"Poly/ML failed:\n{res.stdout}\n{res.stderr}")
        self.assertIn("NBG_ORDERS_VERIFIED_OK", res.stdout)

    def test_obelisk_cli_verification(self):
        theorems_to_verify = [
            "proofPartialOrderRelBetween",
            "proofPartialOrderRefl",
            "proofPartialOrderAntisym",
            "proofPartialOrderTrans",
            "proofStrictPartialOrderIrrefl",
            "proofStrictPartialOrderTrans",
            "proofStrictPartialOrderAsym",
            "proofLinearOrderIsPartialOrder",
            "proofLinearOrderTrichotomy",
            "proofChainTotality",
            "proofLinearOrderSubclassIsChain",
            "proofLeastIsMinimal",
            "proofGreatestIsMaximal",
            "proofLeastUnique",
            "proofGreatestUnique",
            "proofSupremumUnique",
            "proofInfimumUnique",
            "proofGreatestIsSupremum",
            "proofLeastIsInfimum",
            "proofStrictMinInSubclass",
            "proofStrictMinNotRel",
            "proofWellOrderIsStrictLinear",
            "proofWellOrderIsWellFounded",
            "proofWellOrderNonEmptyHasMin",
            "proofInitialSegmentMemberIntro",
            "proofInitialSegmentMemberElim",
            "proofInitialSegmentIsSubclass",
            "proofInitialSegmentDownwardClosed",
            "proofInitialSegmentIrreflSelf",
            "proofInitialSegmentMonotone",
        ]
        for thm in theorems_to_verify:
            res = subprocess.run(
                ["python3", os.path.join(REPO_DIR, "obelisk_cli.py"), "verify", thm],
                capture_output=True,
                text=True,
                timeout=25,
                cwd=REPO_DIR,
            )
            self.assertEqual(res.returncode, 0, f"CLI verification failed for {thm}:\n{res.stdout}\n{res.stderr}")
            self.assertIn("subject reduction: PASS", res.stdout)

    def test_obelisk_cli_catalog_listing(self):
        res = subprocess.run(
            ["python3", os.path.join(REPO_DIR, "obelisk_cli.py"), "list"],
            capture_output=True,
            text=True,
            timeout=15,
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
