#!/usr/bin/env python3
"""
Unit test suite verifying NBGOrders (program/mktd3/library/nbg_orders.ML).
Created for TKT-041, TKT-042, and TKT-043.
Verifies Morse-Kelley class partial orders, strict partial orders, linear orders,
chains, upper/lower bounds, extremal elements, supremum, infimum, well-founded
relations, strict well-orderings, and initial segments with Dunaev Tagged Ordered Pairs.
"""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbg_library  # noqa: E402


class TestNBGOrders(unittest.TestCase):
    def test_orders_in_polyml(self):
        nbg_library.run(self, [
            "mktd3/library/nbg_functions.ML",
            "mktd3/library/nbg_relational_algebra.ML",
            "mktd3/library/nbg_function_spaces.ML",
            "mktd3/library/nbg_quotients.ML",
            "mktd3/library/nbg_orders.ML"], """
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
        """)


if __name__ == "__main__":
    unittest.main()
