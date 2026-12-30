#!/usr/bin/env python3
"""
Unit test suite verifying NBGOrdinalProperties (program/mktd3/library/nbg_ordinal_properties.ML)
Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (TKT-638).
"""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbg_library  # noqa: E402


class TestNBGOrdinalProperties(unittest.TestCase):
    def test_nbg_ordinal_properties_in_polyml(self):
        nbg_library.run(self, ["mktd3/library/nbg_ordinal_properties.ML"], """
        open NBGOrdinalProperties;

        val _ = typeCheck [] proofEmptyIsTransitive;
        val _ = typeCheck [] proofOmegaIsSet;
        val _ = typeCheck [] proofZeroInOmega;
        val _ = typeCheck [] proofOmegaSuccClosed;

        val origTy = typeCheck [] proofSuccPreservesTrans;
        val normPrf = normalizeExpr proofSuccPreservesTrans;
        val normTy = typeCheck [] normPrf;
        val _ = if convType (origTy, normTy) then ()
                else OS.Process.exit OS.Process.failure;
        """)


if __name__ == "__main__":
    unittest.main()
