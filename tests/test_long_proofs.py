#!/usr/bin/env python3
"""tools/long_proofs.py: what it takes for a proof in each format, and the symbols that names for repeated subterms save."""
import os
import sys
import tempfile
import unittest

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from tools import long_proofs  # noqa: E402

TEXTS = {
    "obt": "# a comment\nSchema one (x : A) : (B x) :=\n  (f x) ;\nabbrevFm C := D ;\nExample two of C : B := g ;\n",
    "mktd3": "term theorem one : A\n  := (f x);\nabbrevTerm c := d;\nterm theorem two : B := g;\n",
    "qed": "lemma one : A\nproof\n  f x (\nqed;\ndefinition d : B;\ntheorem two : B\nproof\n  g\nqed;\n",
    "steps": "lemma one (x) |- A\n  by f\ndef D(x) := x\nlemma two |- B\n  g\n",
    "sml": "local\n  val one =\n    let\n      val h = 1\n    in f h end\n  (* a comment *)\n  val two = g\nin end\n",
}


class LongProofs(unittest.TestCase):
    def test_each_format_has_its_two_proofs(self):
        for kind, text in TEXTS.items():
            with self.subTest(kind), tempfile.NamedTemporaryFile("w", suffix=".x") as f:
                f.write(text)
                f.flush()
                found = {name: (size, line) for size, _, name, line in long_proofs.proofs(f.name, kind)}
                self.assertEqual({"one", "two"}, set(found) - {"h"})
                self.assertGreater(found["one"][0], 1)
                line = next(i for i, row in enumerate(text.split("\n"), 1) if " two" in row)
                self.assertEqual(line, found["two"][1])

    def test_a_let_step_does_not_end_a_proof(self):
        with tempfile.NamedTemporaryFile("w", suffix=".obt") as f:
            f.write("Schema one : A :=\n  proof\n    let a := (f b)\n    show A by a\n  qed ;\n")
            f.flush()
            self.assertEqual([13], [size for size, *_ in long_proofs.proofs(f.name, "obt")])

    def test_generated_files_are_left_out(self):
        with tempfile.NamedTemporaryFile("w", suffix=".obt") as f:
            f.write("# Written by tools/set_proofs.py from a.steps.\n" + TEXTS["obt"])
            f.flush()
            self.assertEqual([], list(long_proofs.proofs(f.name, "obt")))

    def test_savings(self):
        term = "(f a b c d e)"                                  # 8 symbols
        self.assertEqual((0, 0), long_proofs.savings(long_proofs.symbols(f"(g {term} x)")))
        # three times 8 symbols become 8 and three names
        self.assertEqual((14, 13), long_proofs.savings(long_proofs.symbols(f"(g {term} {term} {term})")))
        # the shape around the repeated one is repeated, too
        outer = f"(g {term} x y z)"
        one, every = long_proofs.savings(long_proofs.symbols(f"(h {outer} {outer})"))
        self.assertEqual(13, one)
        self.assertLess(0, every)


if __name__ == "__main__":
    unittest.main()
