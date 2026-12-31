"""tools/sml_to_obt.py: a translated program is accepted by the type checker of theory files and prints what the original prints. The
programs: each part of the language once, and the pedestal of NBGT on its axioms, its abbreviations and random steps."""
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "tests")]
import check_nbgt_in_obt as nbgt  # noqa: E402
import time_limit  # noqa: E402
from tools.sml_syntax import Refused  # noqa: E402
from tools.sml_to_obt import translate  # noqa: E402


# the signs of the pages, which only the parts of nbgt_print.ML use that are not translated
NOTATION = [f"program/shared/libs/{f}.ML" for f in ("000_use_all_libs", "display_name", "marked_names")]


class TestSmlToObt(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory(prefix="sml_to_obt_")
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)

    def run_checked(self, *command, **more):
        r = subprocess.run([str(c) for c in command], capture_output=True, text=True, timeout=time_limit.SECONDS, **more)
        self.assertEqual(r.returncode, 0, (r.stdout + r.stderr)[-1500:])
        return r.stdout

    def program(self, *files):
        """The translation of the files, checked and compiled"""
        text, _ = translate([(ROOT / f).read_text() for f in files], self.folder)
        theory = self.folder / "translated.obt"
        theory.write_text(text)
        self.assertIn(" 0 blocks rejected", self.run_checked(ROOT / "obelisk", "check", theory))
        self.run_checked(ROOT / "obelisk", "compile", theory, "-o", self.folder / "translated")
        return self.folder / "translated"

    def original(self, files, main, inputs, before=()):
        """What the original prints for each input"""
        for i, text in enumerate(inputs):
            (self.folder / f"in{i}").write_text(text)
        script = "".join(f'val _ = PolyML.use "{ROOT / f}";\n' for f in [*before, *files]) + f"""
          fun one i = let val h = TextIO.openIn ("{self.folder}/in" ^ Int.toString i) val s = TextIO.inputAll h val out = TextIO.openOut ("{self.folder}/out" ^ Int.toString i)
            in TextIO.output (out, {main} s); TextIO.closeIn h; TextIO.closeOut out end;
          val _ = List.app one (List.tabulate ({len(inputs)}, fn i => i));"""
        self.run_checked("poly", "-q", "--error-exit", input=script, cwd=ROOT / "program")
        return [(self.folder / f"out{i}").read_text() for i in range(len(inputs))]

    def test_every_part_of_the_language(self):
        files = ["tests/sml_to_obt_cases.ML"]
        expected, = self.original(files, "Cases.main", [""])
        self.assertEqual(self.run_checked(self.program(*files), input=""), expected)

    def test_pedestal_of_nbgt(self):
        nbgt.export(str(self.folder), 'PolyML.use "../tests/nbgt_checker_cases.ML"; val _ = NBGTCheckerCases.write "%s/cases.txt" 300;\n' % self.folder)
        steps = [line.split("\t")[0].removesuffix(" 'case theorem") for line in (self.folder / "cases.txt").read_text().splitlines()]
        # the same with a word left out, doubled or exchanged: steps that no caller of the rules would try
        chance, broken = random.Random(1), []
        for step in steps[::3]:
            ws = step.split(" ")
            i, j = chance.randrange(len(ws)), chance.randrange(len(ws))
            broken.append(" ".join([ws[:i] + ws[i + 1:], ws[:i] + [ws[j]] + ws[i:], ws[:i] + [ws[j]] + ws[i + 1:]][chance.randrange(3)]))
        files = ["program/nbgt/nbgt_pedestal.ML", "tests/nbgt_steps_main.ML"]
        inputs = ["", "\n".join(steps + broken)]
        values, answers = self.original(files, "NBGTStepsMain.main", inputs)
        self.assertIn("\nuniverse_least (all ", values)
        lines = answers.splitlines()
        for part in ("(imp ", "NBGT mp: not the premise", "NBGT mp: not an implication", "is free in the premise", "not a well-formed", "Stuck "):
            self.assertTrue(any(part in line for line in lines), part)
        program = self.program(*files)
        self.assertEqual(self.run_checked(program, input=""), values)
        got = self.run_checked(program, input=inputs[1]).splitlines()
        self.assertEqual([(s, a, b) for s, a, b in zip(steps + broken, lines, got) if a != b][:1], [])
        self.assertEqual(len(got), len(lines))

    def test_reader_and_printer_of_nbgt(self):
        """The translated reader and printer print what the originals print: for the theorems of nbgt/theorems.nbgt, and for each theorem with one word changed"""
        whole = (ROOT / "program/nbgt/theorems.nbgt").read_text()
        header, *theorems = re.split(r"\n(?=theorem )", re.sub(r" *#.*", "", whole))
        chance, texts = random.Random(2), [whole, "", "theory NBG;", header + "\ntheorem", "\n".join([header, theorems[0], theorems[0]])]
        for theorem in theorems[:-1]:    # the last one has the longest proof, and is in the whole file
            words = re.findall(r"\w+|[^\w\s]+|\s+", theorem)
            places = [i for i, w in enumerate(words) if w.strip()]
            for _ in range(40):
                i, j = chance.sample(places, 2)
                changed = [words[:i] + words[i + 1:], words[:i] + [words[j]] + words[i + 1:], words[:i] + [words[j], " "] + words[i:]][chance.randrange(3)]
                texts.append(header + "\n" + "".join(changed))
        files = [f"program/nbgt/nbgt_{f}.ML" for f in ("pedestal", "deduction", "print", "reader")] + ["tests/nbgt_reader_main.ML"]
        expected, = self.original(files, "NBGTReaderMain.main", ["\f".join(texts)], NOTATION)
        got = self.run_checked(self.program(*files), input="\f".join(texts))
        parts, found = expected.split("----\n"), got.split("----\n")
        self.assertEqual(len(parts), len(texts))
        for message in ("expected ", "is taken", "the premise is", "the reason proves", "no hypothesis", "free names"):
            self.assertTrue(any(message in part for part in parts), message)
        self.assertEqual([(t[-600:], a, b) for t, a, b in zip(texts, parts, found) if a != b][:1], [])
        self.assertEqual(got, expected)

    def test_refused(self):
        for text, reason in [("val r = ref 0\nfun f x = !x\nval a = f r", "something else than a variable"), ("val r = [ref 0]", "a reference that is passed on"),
                             ("fun f x = while x do ()", "while"), ("val n = ~1", "a negative number"),
                             ("fun f x = x + \"a\"", "string is not int"), ("fun f x = x x", "a type that contains itself"),
                             ("fun member x l = List.exists (fn y => x = y) l\nval a = (member 1 [2], member \"a\" [])", "is not"),
                             ("datatype t = C of int -> int\nfun f (x : t) y = x = y", "= at the type"),
                             ("fun main s = if s = \"\" then raise Empty else s", "`main` gives"), ("functor F () = struct end", "functor")]:
            with self.subTest(text), self.assertRaisesRegex(Refused, reason):
                translate([text], self.folder)


if __name__ == "__main__":
    unittest.main()
