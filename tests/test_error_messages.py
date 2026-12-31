#!/usr/bin/env python3
"""What ./obelisk check says about a .mktd1 or .mktd3 file (tools/error_messages.py): the messages are those of the checkers
themselves, so a message that changes there is noticed here. Every refusal names the line and what was expected."""
import os
import re
import subprocess
import sys
import tempfile
import unittest

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from tools import error_messages  # noqa: E402

HEAD1 = "theory MKTD1A;\n\nlemma t : forall z A B. A c= B --> z in A --> z in B\nproof\n  take z A B;\n  assume h k;\n"
# name -> (file, line of the mistake, parts of the answer)
MKTD1 = {
    "another formula": (HEAD1 + "  show z in B by k;\nqed;\n", 7, ["expected", "z in B", "found", "z in A"]),
    "misspelt name": (HEAD1 + "  have mem : z in B by subE h k;\n  show z in B by men;\nqed;\n", 8, ["`men`", "Try: `mem`"]),
    "exchanged facts": (HEAD1 + "  show z in B by subE h (andE1 (andI h k));\nqed;\n", 7, ["needs a fact", "x in A"]),
    "sign": (HEAD1 + "  show z ∈ B by subE h k;\nqed;\n", 7, ["∈ cannot be used", "write in for ∈"]),
    "no show": (HEAD1 + "  have m : z in B by subE h k;\nqed;\n", None, ["without a `show`"]),
}
HEAD3 = "theory MKTD3;\n\n"
MKTD3 = {
    "another formula": (HEAD3 + "theorem t (z A B : Class) (h : z in A) : z in B = h;\n", 3, ["expected", "z in B", "found", "z in A"]),
    "misspelt name": (HEAD3 + "theorem t (z A : Class) (hyp : z in A) : z in A = hyq;\n", 3, ["`hyq`", "Try: `hyp`"]),
    "sign without meaning": (HEAD3 + "theorem t (z A : Class) (h : z ⊕ A) : z in A = h;\n", 3, ["⊕ has no meaning"]),
    "fst of no conjunction": (HEAD3 + "theorem t (z A : Class) (h : z in A) : z in A = fst(h);\n", 3, ["`fst(h)` needs a proof of P /\\ Q"]),
}


def check(path, *options):
    return subprocess.run([sys.executable, os.path.join(REPO, "tools", "file_commands.py"), "check", path, *options],
                          cwd=REPO, capture_output=True, text=True, timeout=900)


class ErrorMessages(unittest.TestCase):
    def refused(self, cases, ending):
        with tempfile.TemporaryDirectory() as folder:
            for i, (name, (source, line, parts)) in enumerate(cases.items()):
                with self.subTest(case=name):
                    path = os.path.join(folder, f"case{i}{ending}")
                    with open(path, "w", encoding="utf-8") as f:
                        f.write(source)
                    result = check(path)
                    self.assertEqual(result.returncode, 1, result.stdout)
                    if line:
                        self.assertIn(f"line {line}", result.stderr)
                    for part in parts:
                        self.assertIn(part, result.stderr)
                    self.assertIsNone(re.search(r"\x1b|\\[12]\d\d|Exception", result.stderr), result.stderr)

    def test_mktd1(self):
        self.refused(MKTD1, ".mktd1")

    def test_mktd3(self):
        self.refused(MKTD3, ".mktd3")

    def test_the_first_proofs_of_the_tutorial(self):
        result = check(os.path.join(REPO, "examples/tutorial/mktd1_first_proofs.mktd1"))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("accepts 3 theorems", result.stdout)

    def test_a_message_that_no_rule_knows_is_kept(self):
        self.assertIn("something new", error_messages.explain_mktd3("TypeError: something new (line 1)", "theory MKTD3;").problem)
        self.assertIn("something new", error_messages.explain_mktd1("f.mktd1: t: something new", "f.mktd1", "lemma t : A\n").problem)


class Tutorials(unittest.TestCase):
    def test_the_commands_of_the_tutorials_exist(self):
        """Each ./obelisk command that a tutorial tells the reader to type is one of the program, on a file that exists."""
        folder = os.path.join(REPO, "docs/explain/tutorials")
        known = subprocess.run([os.path.join(REPO, "obelisk"), "--help"], cwd=REPO, capture_output=True, text=True)
        self.assertEqual(known.returncode, 0, known.stderr)
        seen = 0
        for name in sorted(os.listdir(folder)):
            if not name.endswith("_tutorial.tex"):
                continue
            with open(os.path.join(folder, name), encoding="utf-8") as f:
                blocks = re.findall(r"\\begin\{lstlisting\}\[style=shell\](.*?)\\end\{lstlisting\}", f.read(), re.S)
            for word, target in re.findall(r"^\./obelisk (\S+)(?: +(\S+))?", "\n".join(blocks), re.M):
                with self.subTest(tutorial=name, command=word):
                    seen += 1
                    self.assertIn(word, known.stdout)
                    if target.startswith("examples/"):
                        self.assertTrue(os.path.exists(os.path.join(REPO, target)), target)
        self.assertGreater(seen, 3)


if __name__ == "__main__":
    unittest.main()
