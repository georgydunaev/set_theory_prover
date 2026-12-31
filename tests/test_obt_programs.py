#!/usr/bin/env python3
"""The type checker and the compiler of theory files as executables (program/obt/programs/*.obt), against
obt_type_checker.ML, obt_extract.ML and obt_left_sides.ML. The compiler written as a theory file translates its own file."""

import contextlib
import io
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_DIR)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test_obt_extract import LEFT_SIDES  # noqa: E402
from tools import check_with_obt, file_commands as cli, theory_files  # noqa: E402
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
        for name in ("check", "check_after", "compile"):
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

    def test_a_file_after_those_it_uses(self):
        """check_after.obt has the verdicts of obt_files.ML: on right and wrong proofs that cite a used file, on a used file that
        this check does not judge again, on names declared twice, and on what cannot be read."""
        nat = WRONG.split("Thm")[0]
        self.path("nat.obt", nat + "Thm one : Nat := 1 ;\nSchema same (n : Nat) : Nat := n ;\n")
        self.path("nat_too.obt", nat)
        cases = {
            "right": 'use "nat.obt";\nThm two : Nat := (succ one) ;\nThm three : Nat := (same two) ;\n',
            "wrong": 'use "nat.obt";\nThm two : Nat := (succ zero) ;\nThm three : Nat := (same one) ;\n',
            "declared": 'use "nat.obt";\nThm one : Nat := 0 ;\n',
            "cut": 'use "nat.obt";\nThm two : Nat := (succ one\n',
            "clash": 'use "nat.obt";\nuse "nat_too.obt";\nThm two : Nat := 0 ;\n',
        }
        for name, text in cases.items():
            with self.subTest(name):
                path, files = self.path(name + ".obt", text), theory_files.Files()
                *used, own = files.closure(path)
                given = "\n".join(files.seen_by_users(p) for p in used) + check_with_obt.SEPARATOR + files.texts[own]
                ours = check_with_obt.printed(os.path.join(self.dir, "check_after"), given)
                expected = obt_verdicts(path)
                if expected[0]["kind"] == "file":
                    self.assertEqual(ours, ["error: " + expected[0]["problem"]])
                else:
                    self.assertEqual(ours, check_with_obt.lines(expected))
                self.assertEqual(name == "right", all(line.endswith("|-") for line in ours))
        self.assertEqual(self.output("check_after", os.path.join(self.dir, "nat.obt")),
                         "error: the byte 28 must stand between the used files and the file\n")

    def test_syntax_error(self):
        self.assertEqual(self.output("check", self.path("cut.obt", "Thm a : Nat")), "error: expected :=, found the end\n")

    def test_own_file_is_translated_as_by_the_sml_extractor(self):
        target = os.path.join(self.dir, "expected.sml")
        self.assertEqual(cli.cmd_extract_obt(OWN, None, target, quiet=True), 0)
        with open(target, encoding="utf-8") as f:
            self.assertEqual(self.output("compile", OWN), f.read())

    def test_left_sides_are_refused_as_by_obelisk_extract(self):
        """The same program, or the same messages, for computation rules that a program can decide and that it cannot."""
        target = os.path.join(self.dir, "left_side.sml")
        for text, words in LEFT_SIDES:
            with self.subTest(text):
                path, messages = self.path("left_side.obt", text), io.StringIO()
                with contextlib.redirect_stderr(messages):
                    status = cli.cmd_extract_obt(path, None, target, quiet=True)
                output = self.output("compile", path)
                if words is None:
                    self.assertEqual(status, 0, messages.getvalue())
                    with open(target, encoding="utf-8") as f:
                        self.assertEqual(output, f.read())
                else:
                    self.assertEqual(status, 1)
                    self.assertIn(words, output)
                    refused = [line for line in messages.getvalue().splitlines() if line.startswith("obelisk extract: ")]
                    self.assertEqual(output.splitlines(), [line.replace("obelisk extract: ", "error: ", 1) for line in refused])


if __name__ == "__main__":
    unittest.main()
