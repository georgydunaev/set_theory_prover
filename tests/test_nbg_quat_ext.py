#!/usr/bin/env python3
"""
Unit test suite verifying NBGQuatExt (program/mktd3/library/nbg_quat_ext.ML)
Architected by Gemini 4 Argon; Implemented by Gemini 3.8 Flash (TKT-630).
"""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbg_library  # noqa: E402
from nbg_pedestal_check import pedestal_verdicts  # noqa: E402


class TestNBGQuatExt(unittest.TestCase):
    def test_nbg_quat_ext_in_polyml(self):
        nbg_library.run(self, ["mktd3/library/nbg_quat_stage3.ML", "mktd3/library/nbg_quat_ext.ML"], """
        open NBGQuatStage3;
        open NBGQuatExt;

        (* 1. Test instantiation in Fau (level 1) *)
        val (prfRefl, tyRefl) = instantiateEqReflSchema Fau (FVar "x");
        val _ = typeCheck [] prfRefl;

        val (prfSym, tySym) = instantiateEqSymSchema Fau (FVar "x") (FVar "y");
        val _ = typeCheck [] prfSym;

        val (prfSyl, tySyl) = instantiateSyllogismSchema Fau (TSet (FVar "A")) (TSet (FVar "B")) (TSet (FVar "C"));
        val _ = typeCheck [] prfSyl;

        (* 2. Test that calling in Tau raises StratificationError *)
        val tauRejected =
          (instantiateEqReflSchema Tau (FVar "x"); false)
          handle StratificationError _ => true;
        val _ = if tauRejected then () else OS.Process.exit OS.Process.failure;
        """)

    def test_the_pedestal_checks_an_instance_of_a_quoted_schema(self):
        instance = 'ETLam ("A", ClassSort, #1 (NBGQuatStage3.instantiateSeparationRussellProof NBGQuatStage3.Fau (FVar "A")))'
        self.assertEqual(pedestal_verdicts("StageIII_MetaQuotation", [instance]), {instance: None})


if __name__ == "__main__":
    unittest.main()
