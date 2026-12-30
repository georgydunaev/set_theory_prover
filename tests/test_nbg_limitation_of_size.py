#!/usr/bin/env python3
"""
Unit test suite verifying NBGLimitationOfSize (program/mktd3/library/nbg_limitation_of_size.ML)
Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (TKT-637).
"""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbg_library  # noqa: E402


class TestNBGLimitationOfSize(unittest.TestCase):
    def test_nbg_limitation_of_size_in_polyml(self):
        nbg_library.run(self, ["mktd3/library/nbg_limitation_of_size.ML"], """
        open NBGLimitationOfSize;

        val _ = typeCheck [] proofRussellInjectsUniv;
        val _ = typeCheck [] proofUnivInjectionImpliesNotSet;
        """)


if __name__ == "__main__":
    unittest.main()
