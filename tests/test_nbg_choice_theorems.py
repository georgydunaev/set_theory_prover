#!/usr/bin/env python3
"""
Unit test suite verifying NBGChoiceTheorems (program/mktd3/library/nbg_choice_theorems.ML)
Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (TKT-636).
"""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbg_library  # noqa: E402


class TestNBGChoiceTheorems(unittest.TestCase):
    def test_nbg_choice_theorems_in_polyml(self):
        nbg_library.run(self, ["mktd3/library/nbg_choice_theorems.ML"], """
        open NBGChoiceTheorems;

        val _ = typeCheck [] proofChoiceFromNonEmptyClass;
        val _ = typeCheck [] proofSingletonChoiceEq;
        """)


if __name__ == "__main__":
    unittest.main()
