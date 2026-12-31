#!/usr/bin/env python3
"""The experiment program/experiments/cakeml (#8523): the programs of a theory file, universal and typed, print the same
when CakeML compiles them as when Poly/ML compiles the same source."""
import importlib.util
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
import time_limit

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_DIR)
from tools import theory_files  # noqa: E402
PATH = os.path.join(REPO_DIR, "program", "experiments", "cakeml", "cakeml_program.py")
spec = importlib.util.spec_from_file_location("cakeml_program", PATH)
experiment = importlib.util.module_from_spec(spec)
spec.loader.exec_module(experiment)

CHECK = os.path.join(REPO_DIR, "program", "obt", "programs", "check.obt")
CALCULATOR = os.path.join(REPO_DIR, "examples", "obt", "calculator.obt")
# the second factor and the product do not fit into 64 bits; an empty line ends the calculator
SUMS = b"1 + 2\n12 * 99999999999999999999\nword\n\n"
FAULTY = [b"", b"Thm a : (b := c ;", b'\377\200 "open',
          b"Type Bool Formation Bool : type ; Introduction true : Bool ; End ;\nThm x : Bool := false ;"]

# prints its text backwards and then "!": `last` is written with the eliminator, `mirror` with rules calls it in a loop
MIRROR = """
Const listRec (A : type) (P(l : (List A)) : type) (y : (P (nil A))) (z(x : A) (l : (List A)) (r : (P l)) : (P (cons A x l))) (l : (List A)) |- (listRec A P y z l) : (P l) ;
  Computation
    (A : type) (P(l : (List A)) : type) (y : (P (nil A))) (z(x : A) (l : (List A)) (r : (P l)) : (P (cons A x l)))
      |- (listRec A P y z (nil A)) =COMP= y : (P (nil A)) ;
    (A : type) (P(l : (List A)) : type) (y : (P (nil A))) (z(x : A) (l : (List A)) (r : (P l)) : (P (cons A x l))) (x : A) (l : (List A))
      |- (listRec A P y z (cons A x l)) =COMP= (z x l (listRec A P y z l)) : (P (cons A x l)) ;
End ;
Const last (n : Nat) (l : (List Nat)) |- (last n l) : (List Nat) ;
  Computation
    (n : Nat) (l : (List Nat)) |- (last n l) =COMP= (listRec Nat (k. (List Nat)) (cons Nat n (nil Nat)) (h. t. r. (cons Nat h r)) l) : (List Nat) ;
End ;
Const mirror (l : (List Nat)) |- (mirror l) : (List Nat) ;
  Computation
    (mirror (nil Nat)) =COMP= (nil Nat) : (List Nat) ;
    (h : Nat) (l : (List Nat)) |- (mirror (cons Nat h l)) =COMP= (last h (mirror l)) : (List Nat) ;
End ;
Const main (input : String) |- (main input) : String ;
  Computation
    (input : String) |- (main input) =COMP= (fromCodes (last 33 (mirror (codes input)))) : String ;
End ;
"""


def printed(program, text):
    done = subprocess.run([program], input=text, capture_output=True, timeout=time_limit.SECONDS,
                          env={**os.environ, "CML_HEAP_SIZE": "500", "CML_STACK_SIZE": "200"})
    return done.returncode, done.stdout


@unittest.skipUnless(os.path.exists(os.path.join(experiment.CAKEML, "cake")), "no CakeML compiler (CAKEML_DIR): bash tools/install_cakeml.sh")
@unittest.skipUnless(shutil.which("gcc") and shutil.which("polyc"), "gcc and polyc are needed")
class TestObtCakeML(unittest.TestCase):
    def compare(self, source, inputs, universal):
        with tempfile.TemporaryDirectory() as work:
            cake, poly = os.path.join(work, "cake"), os.path.join(work, "poly")
            experiment.compile_cakeml(experiment.program_text(source, "cakeml", universal), cake)
            experiment.compile_sml(experiment.program_text(source, "sml", universal), poly)
            for text in inputs:
                with self.subTest(source=os.path.basename(source), universal=universal, text=text[:40]):
                    self.assertEqual(printed(cake, text), printed(poly, text))
            return printed(cake, inputs[0])[1]

    def test_calculator(self):
        for universal in (False, True):
            self.assertIn(b"1199999999999999999988", self.compare(CALCULATOR, [SUMS, b""], universal))

    def test_a_program_with_a_part_without_types(self):
        """listRec has no SML type, so the program is written on the one type ObtRuntime.V."""
        functions = theory_files.Files().whole(CALCULATOR).split("Const main (input : String)")[0]
        with tempfile.TemporaryDirectory() as work:
            source = os.path.join(work, "mirror.obt")
            with open(source, "w", encoding="utf-8") as f:
                f.write(functions + MIRROR)
            self.assertFalse(experiment.is_typed(experiment.extracted(source)))
            self.assertTrue(experiment.is_typed(experiment.extracted(CALCULATOR)))
            self.assertEqual(self.compare(source, [b"abc", b"", bytes(range(256)) * 4], False), b"cba!")

    def test_the_command(self):
        """./obelisk compile --target cakeml: a proof checker accepts a proof and refuses a wrong one, as when Poly/ML compiled it."""
        command = [sys.executable, os.path.join(REPO_DIR, "tools", "file_commands.py"), "compile"]
        checker = os.path.join(REPO_DIR, "program", "obt", "checkers", "nbgt_checker.obt")
        with tempfile.TemporaryDirectory() as work:
            programs = [os.path.join(work, target) for target in ("cakeml", "sml")]
            for program in programs:
                subprocess.run(command + [checker, "-o", program, "--target", os.path.basename(program)], check=True, capture_output=True)
            for text, last in ((b"'x free refl 'a theorem", b"end"), (b"bot 'a theorem", b"error: "), (b"", b"end")):
                with self.subTest(text=text):
                    cake, poly = (printed(program, text) for program in programs)
                    self.assertEqual(cake, poly)
                    self.assertTrue(cake[1].splitlines()[-1].startswith(last), cake)

    def test_type_checker(self):
        texts = []
        for name in ("program/obt/std/string.obt", "examples/obt/first_theorems.obt", "program/obt/zfct.obt", "examples/obt/programs.obt"):
            texts.append(theory_files.Files().whole(os.path.join(REPO_DIR, name)).encode())
        for universal in (False, True):
            self.assertIn(b"|rule|-\n", self.compare(CHECK, texts + FAULTY, universal))


class TestWithoutTheCompiler(unittest.TestCase):
    def test_the_command_names_the_installer(self):
        with tempfile.TemporaryDirectory() as work:
            program = os.path.join(work, "program")
            done = subprocess.run([sys.executable, os.path.join(REPO_DIR, "tools", "file_commands.py"), "compile", CALCULATOR, "-o", program, "--target", "cakeml"],
                                  capture_output=True, text=True, env={**os.environ, "CAKEML_DIR": work})
            self.assertEqual(done.returncode, 1)
            self.assertIn("tools/install_cakeml.sh", done.stderr)
            self.assertFalse(os.path.exists(program))


if __name__ == "__main__":
    unittest.main()
