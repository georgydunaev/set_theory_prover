"""The export of BASE to Rocq: the proofs are accepted, and broken copies are refused."""
import os
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
import check_base_in_rocq as base  # noqa: E402

# (what is wrong, theorem, old text, new text); each old text occurs in the section of the theorem
BROKEN = [
    ("another statement", "russell_class_is_proper", "Prf (neg (ex ", "Prf (neg (all "),
    ("bot as the statement", "empty_is_empty",
     "Prf (all (fun b0 => (neg (isin b0 (cls (fun b1 => bot)))))).", "Prf bot."),
    ("the wrong half of a conjunction", "empty_is_empty", "conjE2", "conjE1"),
    ("another hypothesis", "class_term_unique", "(older last)", "last"),
    ("another axiom", "comprehension", "@comprehension_intro", "@comprehension_elim"),
    ("comprehension for another formula", "universal_class_members", "(fun x => (neg bot))", "(fun x => bot)"),
]


@unittest.skipUnless(shutil.which("coqc"), "Rocq is not installed")
class TestBaseRocq(unittest.TestCase):
    def test_export(self):
        with tempfile.TemporaryDirectory() as folder:
            base.export(folder)
            accepted, output = base.check(folder)
            self.assertTrue(accepted, output[-2000:])
            path = os.path.join(folder, "base_proofs.v")
            with open(path) as f:
                text = f.read()
            for what, theorem, old, new in BROKEN:
                with self.subTest(what):
                    start = text.index("Theorem %s :" % theorem)
                    end = text.index("Qed.", start)
                    self.assertIn(old, text[start:end])
                    with open(path, "w") as f:
                        f.write(text[:start] + text[start:end].replace(old, new, 1) + text[end:])
                    accepted, output = base.rocq(folder, "base_proofs")
                    self.assertFalse(accepted, "Rocq accepted: " + what)
                    self.assertIn("Error", output)
            # a proof that assumes something more is noticed although Rocq accepts it
            with open(path, "w") as f:
                f.write(text + "Axiom more : Prf bot.\nTheorem wrong : Prf bot.\nProof. exact more. Qed.\n"
                               "Print Assumptions wrong.\n")
            self.assertFalse(base.check(folder)[0])


if __name__ == "__main__":
    unittest.main()
