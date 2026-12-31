#!/usr/bin/env python3
"""./obelisk run: the programs hello.obt, calculator.obt, parity.obt and totals.obt of examples/obt/ in a terminal."""

import contextlib
import io
import os
import random
import select
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, REPO_DIR)
from tools import file_commands, kept_programs  # noqa: E402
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

    @unittest.skipUnless(shutil.which("gcc") and shutil.which("polyc"), "polyc links with gcc")
    def test_the_same_program_is_not_compiled_twice(self):
        """tools/kept_programs.py"""
        hello = os.path.join(REPO_DIR, "examples", "obt", "hello.obt")
        with open(hello, encoding="utf-8") as f:
            text = f.read().replace('use "', 'use "' + os.path.dirname(hello) + "/")
        made, extracted = [], []
        native, poly = file_commands.native_program, file_commands.run_polyml

        def counted(*arguments):
            made.append(arguments)
            return native(*arguments)

        def counted_poly(*arguments, **options):
            extracted.append(arguments)
            return poly(*arguments, **options)
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(kept_programs, "STORE", os.path.join(tmp, "kept")), \
                mock.patch.object(file_commands, "native_program", counted), mock.patch.object(file_commands, "run_polyml", counted_poly):
            source, program = os.path.join(tmp, "p.obt"), os.path.join(tmp, "p")

            def compiled(text, **options):
                """(was it extracted, was it compiled, what the program prints)"""
                made.clear()
                extracted.clear()
                with open(source, "w", encoding="utf-8") as f:
                    f.write(text)
                with contextlib.redirect_stdout(io.StringIO()):
                    status = file_commands.cmd_compile_obt(source, program, **options)
                self.assertEqual(status, 0)
                return len(extracted), len(made), subprocess.run([program], input="", capture_output=True, text=True, timeout=100, check=True).stdout
            theorem = "\nType Unit Formation Unit : type ; Introduction unit : Unit ; End ;\nThm t : Unit := unit ;\n"
            answer = "Hello, World!\n"
            self.assertEqual(compiled(text), (1, 1, answer))
            self.assertEqual(compiled(text), (0, 0, answer))
            self.assertEqual(compiled(text + theorem), (1, 0, answer))    # what main does not need changes no program
            self.assertEqual(compiled(text, fresh=True), (1, 1, answer))
            changed = text.replace("World", "Moon")
            self.assertNotEqual(changed, text)
            self.assertEqual(compiled(changed), (1, 1, "Hello, Moon!\n"))
            for name in os.listdir(kept_programs.STORE):    # damaged files are thrown away
                with open(os.path.join(kept_programs.STORE, name), "ab") as f:
                    f.write(b"x")
            self.assertEqual(compiled(text), (1, 1, answer))
            # a file that the type checker refuses gets no program, whatever is kept
            with open(source, "w", encoding="utf-8") as f:
                f.write(text + theorem.replace(":= unit", ":= Unit"))
            with contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(file_commands.cmd_compile_obt(source, os.path.join(tmp, "refused")), 1)
            self.assertFalse(os.path.exists(os.path.join(tmp, "refused")))
            with mock.patch.object(kept_programs, "KEPT", 2):
                kept_programs.write("new", b"data")
            self.assertEqual(len(os.listdir(kept_programs.STORE)), 2)
            self.assertEqual(kept_programs.read("new"), b"data")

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


class TestAbstractPrograms(unittest.TestCase):
    """program/obt/std/abstract.obt and its example examples/obt/parity.obt."""

    PARITY = os.path.join(REPO_DIR, "examples", "obt", "parity.obt")

    def compiled(self, text):
        """The output of ./obelisk compile for a text in the place of parity.obt."""
        text = text.replace("../../program", os.path.join(REPO_DIR, "program"))
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "parity.obt")
            with open(path, "w", encoding="ascii") as file:
                file.write(text)
            return subprocess.run([os.path.join(REPO_DIR, "obelisk"), "compile", path], capture_output=True, text=True,
                                  timeout=110, check=False).stdout

    def test_there_is_no_axiom(self):
        with open(self.PARITY, encoding="ascii") as file:
            out = self.compiled(file.read())
        self.assertIn("[PASS]", out)
        self.assertIn("proved    the_lines_agree", out)
        self.assertNotIn("axiom", out.lower())

    def test_a_wrong_homomorphism_is_refused(self):
        """With "or" for the sum of two parities, odd is no homomorphism, and nothing about programs follows."""
        with open(self.PARITY, encoding="ascii") as file:
            text = file.read()
        right = "(on_parities adding x y) =COMP= (xor x y)"
        self.assertIn(right, text)
        out = self.compiled(text.replace(right, "(on_parities adding x y) =COMP= (orb x y)"))
        for name in ("odd_keeps", "parity_of", "the_lines_agree"):
            self.assertIn("rejected  " + name, out)

    def test_the_program_computes(self):
        rng = random.Random(2)
        for numbers in [[], [0], [123456789123456789, 987654321987654321, 7], [rng.randrange(10 ** 12) for _ in range(20)]]:
            with self.subTest(numbers):
                result = 1 + sum(n * n for n in numbers)
                self.assertEqual(run("parity.obt", " ".join(map(str, numbers)) + "\n"),
                                 (0, "1 + the sum of the squares: %d\ncomputed from the parities alone: %s\n"
                                  % (result, "odd" if result % 2 else "even"), ""))


class TestServer(unittest.TestCase):
    """program/obt/std/later.obt and its example examples/obt/totals.obt."""

    TOTALS = os.path.join(REPO_DIR, "examples", "obt", "totals.obt")

    def test_there_is_no_axiom(self):
        done = subprocess.run([os.path.join(REPO_DIR, "obelisk"), "compile", self.TOTALS], capture_output=True, text=True, timeout=110, check=False)
        self.assertEqual(done.returncode, 0, done.stdout)
        self.assertNotIn("axioms:", done.stdout)
        for name in ("answers_right", "answers_in_time"):
            self.assertIn("proved    " + name, done.stdout)

    def test_each_request_is_answered_before_the_next(self):
        rng = random.Random(4)
        with tempfile.TemporaryDirectory() as tmp:
            program = os.path.join(tmp, "totals")
            subprocess.run([os.path.join(REPO_DIR, "obelisk"), "compile", self.TOTALS, "-o", program], capture_output=True, timeout=110, check=True)
            server = subprocess.Popen([program], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
            total = 0
            try:
                for n in [0, 7, 10 ** 30] + [rng.randrange(10 ** 9) for _ in range(20)]:
                    server.stdin.write(b"%d\n" % n)
                    server.stdin.flush()
                    total += n
                    ready, _, _ = select.select([server.stdout], [], [], 20)
                    self.assertTrue(ready, "no answer before the next request")
                    self.assertEqual(server.stdout.readline(), b"%d\n" % total)
                server.stdin.close()
                self.assertEqual(server.wait(20), 0)
            finally:
                server.kill()
                server.wait()
                server.stdout.close()


if __name__ == "__main__":
    unittest.main()
