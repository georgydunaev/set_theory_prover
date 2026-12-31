"""The export of BASE to Rocq: the proofs are accepted, and broken copies are refused."""
import os
import re
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
import check_base_in_rocq as base  # noqa: E402

# (what is wrong, theorem, old text, new text); each old text occurs in the section of the theorem
BROKEN = [
    ("another statement", "russell_class_is_proper", "(neg (isin b0 b0))", "(isin b0 b0)"),
    ("bot as the statement", "empty_is_empty", "Prf (all (fun b0 => (neg (isin b0 empty_class)))).", "Prf bot."),
    ("the wrong half of a conjunction", "empty_is_empty", "conjE2", "conjE1"),
    ("another hypothesis", "class_term_unique", "(older last)", "last"),
    ("another axiom", "comprehension", "@comprehension_intro", "@comprehension_elim"),
    ("comprehension for another formula", "universal_class_members", "=> (neg bot))", "=> bot)"),
]


class TestFiles(unittest.TestCase):
    def test_every_library_of_the_pages_is_exported(self):
        with open(os.path.join(base.ROOT, "program", "base", "site", "BASE_html_generator.ML")) as f:
            pages = set(re.findall(r'"(?:base/)?((?:base|class)_\w+\.ML)"', f.read())) - {"base_axioms_used.ML"}
        self.assertIn("base_files.ML", pages)
        self.assertEqual({p for p in pages if "base/" + p not in base.FILES}, set())


@unittest.skipUnless(shutil.which("coqc"), "Rocq is not installed: apt-get install -y --no-install-recommends coq")
class TestBaseRocq(unittest.TestCase):
    def refused(self, folder, name, text, what):
        with open(os.path.join(folder, name + ".v"), "w") as f:
            f.write(text)
        accepted, output = base.rocq(folder, name)
        self.assertFalse(accepted, "Rocq accepted: " + what)
        self.assertIn("Error", output)

    def test_export(self):
        with tempfile.TemporaryDirectory() as folder:
            base.export(folder)
            accepted, output = base.check(folder)
            self.assertTrue(accepted, output[-2000:])
            # [WHY] The library before base_proofs.v is changed, because it needs the compiled base_proofs.
            with open(os.path.join(folder, "base_library_proofs.v")) as f:
                library = f.read()
            old = "Definition inter (a : Cls) (b : Cls) : Cls := (cls (fun b0 => (conj (isin b0 a) (isin b0 b))))."
            self.assertIn(old, library)
            self.refused(folder, "base_library_proofs", library.replace(old, old.replace("(isin b0 b)", "(isin b b0)")),
                         "another definition")

            with open(os.path.join(folder, "base_proofs.v")) as f:
                text = f.read()
            for what, theorem, old, new in BROKEN:
                with self.subTest(what):
                    start = text.index("Theorem %s :" % theorem)
                    end = text.index("Qed.", start)
                    self.assertIn(old, text[start:end])
                    self.refused(folder, "base_proofs", text[:start] + text[start:end].replace(old, new, 1) + text[end:],
                                 what)
            # a proof that assumes something more is noticed although Rocq accepts it
            with open(os.path.join(folder, "base_proofs.v"), "w") as f:
                f.write(text + "Axiom a_name_so_long_that_rocq_writes_the_colon_on_the_next_line_of_its_answer :\n"
                               "  forall P Q R : Fm, Prf (imp P (imp Q (imp R bot))).\n"
                               "Theorem wrong : Prf (imp bot (imp bot (imp bot bot))).\n"
                               "Proof. exact (a_name_so_long_that_rocq_writes_the_colon_on_the_next_line_of_its_answer"
                               " _ _ _). Qed.\nPrint Assumptions wrong.\n")
            accepted, output = base.check_file(folder, "base_proofs")
            self.assertFalse(accepted)
            self.assertIn("not declared", output)


if __name__ == "__main__":
    unittest.main()
