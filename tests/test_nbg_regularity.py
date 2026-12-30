#!/usr/bin/env python3
"""
Unit test suite verifying NBGRegularity (program/mktd3/library/nbg_regularity.ML)
Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (TKT-629).
"""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbg_library  # noqa: E402


class TestNBGRegularity(unittest.TestCase):
    def test_nbg_regularity_in_polyml(self):
        nbg_library.run(self, ["mktd3/library/nbg_regularity.ML"], """
        open NBGRegularity;

        val origTy = typeCheck [] proofNoSelfMembership;
        val normPrf = normalizeExpr proofNoSelfMembership;
        val normTy = typeCheck [] normPrf;
        val _ = if convType (origTy, normTy) then ()
                else OS.Process.exit OS.Process.failure;

        val origTy2 = typeCheck [] proofNoTwoCycle;
        val normPrf2 = normalizeExpr proofNoTwoCycle;
        val normTy2 = typeCheck [] normPrf2;
        val _ = if convType (origTy2, normTy2) then ()
                else OS.Process.exit OS.Process.failure;

        val origTy3 = typeCheck [] proofUniversalClassNotSet;
        val normPrf3 = normalizeExpr proofUniversalClassNotSet;
        val normTy3 = typeCheck [] normPrf3;
        val _ = if convType (origTy3, normTy3) then ()
                else OS.Process.exit OS.Process.failure;
        """)


if __name__ == "__main__":
    unittest.main()
