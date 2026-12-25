#!/usr/bin/env python3
"""./obelisk run: the programs examples/obt/hello.obt and examples/obt/calculator.obt in a terminal."""

import os
import random
import shutil
import subprocess
import sys
import tempfile
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
USAGE = "expected NUMBER + NUMBER or NUMBER * NUMBER\n"


def command(name):
    return [os.path.join(REPO_DIR, "obelisk"), "run", os.path.join(REPO_DIR, "examples", "obt", name)]


def run(name, typed):
    res = subprocess.run(command(name), input=typed, capture_output=True, text=True, timeout=110)
    return res.returncode, res.stdout, res.stderr


class TestObtRun(unittest.TestCase):
    def test_hello(self):
        self.assertEqual(run("hello.obt", ""), (0, "Hello, World!\n", ""))

    def test_hello_characters_have_8_bits(self):
        # [WHY] the type checker gives up on chr8 of a code above about 8; the program computes all of them
        library = os.path.join(REPO_DIR, "program", "obt", "std", "string.obt")
        codes = list(range(256))
        listed = "(nil Nat)"
        for code in reversed(codes):
            listed = "(cons Nat %d %s)" % (code, listed)
        text = ('use "%s";\nConst main (input : String) |- (main input) : String ;\n  Computation\n'
                '    (input : String) |- (main input) =COMP= (cat (fromCodes %s) (fromCodes (codes input))) : String ;\nEnd ;\n' % (library, listed))
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "codes.obt")
            with open(path, "w", encoding="utf-8") as file:
                file.write(text)
            res = subprocess.run(command(path), input=bytes(codes), capture_output=True, timeout=110, check=False)
        self.assertEqual((res.returncode, res.stderr), (0, b""))
        self.assertEqual(res.stdout, bytes(codes) * 2)

    def test_calculator_answers(self):
        rng = random.Random(1)
        numbers = [0, 1, 9, 10, 99, 2 ** 32 - 1, 2 ** 64 - 1] + [rng.randrange(10 ** rng.randrange(1, 30)) for _ in range(20)]
        lines, answers = [], []
        for _ in range(150):
            a, b, op = rng.choice(numbers), rng.choice(numbers), rng.choice("+*")
            lines.append(rng.choice(["%d%s%d", "%d %s %d", " %d  %s%d "]) % (a, op, b))
            answers.append("%d\n" % (a + b if op == "+" else a * b))
        for wrong in ["abc", "1 +", "+ 1", "5 5 + 1", "1 + 5 5", "1 - 2", "1 + 2 + 3", "12", " "]:
            lines.append(wrong)
            answers.append(USAGE)
        lines.append("007 + 0")
        answers.append("7\n")
        code, out, err = run("calculator.obt", "\n".join(lines) + "\n\n")
        self.assertEqual((code, err), (0, ""))
        self.assertEqual(out.split("> ")[1:], answers + [""])

    @unittest.skipUnless(shutil.which("gcc") and shutil.which("polyc"), "polyc links with gcc")
    def test_executable(self):
        def compile_to(target, output):
            return subprocess.run([sys.executable, os.path.join(REPO_DIR, "tools", "file_commands.py"), "compile", target, "-o", output],
                                  capture_output=True, text=True, timeout=110)
        examples = os.path.join(REPO_DIR, "examples", "obt")
        with tempfile.TemporaryDirectory() as tmp:
            for name, typed, answer in (("hello", "", "Hello, World!\n"), ("calculator", "6 * 7\n", "42\n")):
                program = os.path.join(tmp, name)
                done = compile_to(os.path.join(examples, name + ".obt"), program)
                self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
                # it needs the shared library of Poly/ML (libpolyml), not the repository
                res = subprocess.run([program], input=typed, capture_output=True, text=True, timeout=100, cwd=tmp, env={}, check=False)
                self.assertEqual((res.returncode, res.stderr), (0, ""))
                self.assertIn(answer, res.stdout)
            none = compile_to(os.path.join(examples, "programs.obt"), os.path.join(tmp, "none"))
            self.assertEqual(none.returncode, 1)
            self.assertIn("no function main", none.stderr)
            self.assertFalse(os.path.exists(os.path.join(tmp, "none")))
            self.assertEqual(sorted(os.listdir(tmp)), ["calculator", "hello"])

    def test_calculator_end_of_input(self):
        self.assertEqual(run("calculator.obt", "2*3")[1].split("> ")[1], "\n6\n")

    def test_calculator_answers_each_line_before_the_next_is_typed(self):
        with subprocess.Popen(command("calculator.obt"), stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
            def until_prompt():
                text = b""
                while not text.endswith(b"> "):
                    byte = process.stdout.read(1)
                    self.assertTrue(byte, text)
                    text += byte
                return text.decode()
            until_prompt()
            for typed, answer in (("12 + 30", "42\n> "), ("6 * 7", "42\n> ")):
                process.stdin.write((typed + "\n").encode())
                process.stdin.flush()
                self.assertEqual(until_prompt(), answer)
            process.stdin.write(b"\n")
            process.stdin.flush()
            self.assertEqual(process.wait(timeout=100), 0)


if __name__ == "__main__":
    unittest.main()
