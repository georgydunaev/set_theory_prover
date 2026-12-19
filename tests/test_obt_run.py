#!/usr/bin/env python3
"""./obelisk run: the programs examples/obt/hello.obt and examples/obt/calculator.obt in a terminal."""

import os
import random
import subprocess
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
            self.assertEqual(process.wait(timeout=30), 0)


if __name__ == "__main__":
    unittest.main()
