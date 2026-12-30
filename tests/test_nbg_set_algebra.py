#!/usr/bin/env python3
"""
Unit test suite verifying NBGSetAlgebra (program/mktd3/library/nbg_set_algebra.ML).
Implements Ticket TKT-025.
"""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbg_library  # noqa: E402


class TestNBGSetAlgebra(unittest.TestCase):
    def test_nbg_set_algebra_lemmas_in_polyml(self):
        out = nbg_library.run(self, ["mktd3/library/nbg_set_algebra.ML"], r"""
        open NBGSetAlgebra;

        val ty1 = typeCheck [] proofInterIdemp;
        val ty2 = typeCheck [] proofUnionIdemp;
        val ty3 = typeCheck [] proofInterSubLeft;
        val ty4 = typeCheck [] proofInterSubRight;
        val ty5 = typeCheck [] proofUnionSubLeft;
        val ty6 = typeCheck [] proofUnionSubRight;
        val ty7 = typeCheck [] proofInterEmptyRight;
        val ty8 = typeCheck [] proofUnionEmptyRight;
        val ty9 = typeCheck [] proofInterComm;
        val ty10 = typeCheck [] proofUnionComm;
        val ty11 = typeCheck [] proofInterEmptyLeft;
        val ty12 = typeCheck [] proofUnionEmptyLeft;
        val ty13 = typeCheck [] proofSubRefl;
        val ty14 = typeCheck [] proofSubTrans;
        val ty15 = typeCheck [] proofInterSubBoth;
        val ty16 = typeCheck [] proofUnionSubBoth;
        val ty17 = typeCheck [] proofInterUnionAbsorb;
        val ty18 = typeCheck [] proofUnionInterAbsorb;

        val _ = print ("INTER_IDEMP=" ^ typeToString ty1 ^ "\n");
        val _ = print ("UNION_IDEMP=" ^ typeToString ty2 ^ "\n");
        val _ = print ("INTER_SUB_LEFT=" ^ typeToString ty3 ^ "\n");
        val _ = print ("INTER_SUB_RIGHT=" ^ typeToString ty4 ^ "\n");
        val _ = print ("UNION_SUB_LEFT=" ^ typeToString ty5 ^ "\n");
        val _ = print ("UNION_SUB_RIGHT=" ^ typeToString ty6 ^ "\n");
        val _ = print ("INTER_COMM=" ^ typeToString ty9 ^ "\n");
        val _ = print ("UNION_COMM=" ^ typeToString ty10 ^ "\n");
        val _ = print ("SUB_REFL=" ^ typeToString ty13 ^ "\n");
        val _ = print ("SUB_TRANS=" ^ typeToString ty14 ^ "\n");
        val _ = print ("INTER_UNION_ABSORB=" ^ typeToString ty17 ^ "\n");
        val _ = print ("UNION_INTER_ABSORB=" ^ typeToString ty18 ^ "\n");
        """)
        self.assertIn("INTER_IDEMP=", out)
        self.assertIn("UNION_IDEMP=", out)
        self.assertIn("INTER_SUB_LEFT=", out)
        self.assertIn("UNION_SUB_LEFT=", out)
        self.assertIn("INTER_COMM=", out)
        self.assertIn("UNION_COMM=", out)
        self.assertIn("SUB_REFL=", out)
        self.assertIn("SUB_TRANS=", out)
        self.assertIn("INTER_UNION_ABSORB=", out)
        self.assertIn("UNION_INTER_ABSORB=", out)


if __name__ == "__main__":
    unittest.main()
