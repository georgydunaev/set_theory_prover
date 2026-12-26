#!/usr/bin/env python3
"""The type checker and the compiler of theory files as executables (program/obt/programs/*.obt), against
obt_type_checker.ML and obt_extract.ML. The compiler written as a theory file translates its own file."""

import os
import shutil
import subprocess
import sys
import tempfile
import unittest

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_DIR)
from tools import file_commands as cli  # noqa: E402
from tools.theory_check import obt_verdicts  # noqa: E402

OBT = os.path.join(REPO_DIR, "program", "obt")
OWN = os.path.join(OBT, "obt_type_checker.obt")
WRONG = ("Type Nat Formation Nat : type ; Introduction 0 : Nat ; (n : Nat) |- (succ n) : Nat ; End ;\n"
         "Thm a : Nat := b ;\nThm c : Nat := 1 ;\n")


@unittest.skipUnless(shutil.which("gcc") and shutil.which("polyc"), "polyc links with gcc")
class TestObtPrograms(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.dir = tmp.name
        for name in ("check", "compile"):
            if cli.cmd_compile_obt(os.path.join(OBT, "programs", name + ".obt"), os.path.join(cls.dir, name)) != 0:
                raise AssertionError(f"{name}.obt was not compiled")

    def path(self, name, text):
        path = os.path.join(self.dir, name)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
        return path

    def output(self, program, path):
        with open(path, "rb") as f:
            res = subprocess.run([os.path.join(self.dir, program)], stdin=f, capture_output=True, text=True,
                                 timeout=110, check=False)
        self.assertEqual((res.returncode, res.stderr), (0, ""))
        return res.stdout

    def test_verdicts(self):
        wrong = self.path("wrong.obt", WRONG)
        for path in (OWN, os.path.join(OBT, "hott.obt"), os.path.join(OBT, "antt.obt"), os.path.join(OBT, "hiobtt.obt"), os.path.join(OBT, "cuagda.obt"),
                     os.path.join(OBT, "isabelle.obt"), os.path.join(OBT, "mktd1b.obt"),
                     os.path.join(OBT, "metamath.obt"), wrong):
            with self.subTest(path):
                expected = [f"{b['block']}|{b['part']}|{b['kind']}|{b['problem'] or '-'}" for b in obt_verdicts(path)]
                self.assertEqual(self.output("check", path).splitlines(), expected)
        self.assertEqual([line.endswith("|-") for line in expected][-2:], [False, True])  # of the wrong file

    def test_syntax_error(self):
        self.assertEqual(self.output("check", self.path("cut.obt", "Thm a : Nat")), "error: expected :=, found the end\n")

    def test_own_file_is_translated_as_by_the_sml_extractor(self):
        target = os.path.join(self.dir, "expected.sml")
        self.assertEqual(cli.cmd_extract_obt(OWN, None, target, quiet=True), 0)
        with open(target, encoding="utf-8") as f:
            self.assertEqual(self.output("compile", OWN), f.read())


if __name__ == "__main__":
    unittest.main()
