"""tools/sml_to_obt.py: a translated program is accepted by the type checker of theory files and prints what the original prints. The
programs: each part of the language once, the pedestal, reader and printer of NBGT, and the reader and printer of the terms of MKTD3."""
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

    def with_a_changed_word(self, text, number, chance=None):
        """number copies of text, in each of which a word is left out, or is exchanged for or preceded by another one"""
        self.chance = chance = chance or getattr(self, "chance", random.Random(2))
        words = re.findall(r"\w+|[^\w\s]+|\s+", text)
        places = [i for i, w in enumerate(words) if w.strip()]
        for _ in range(number):
            i, j = chance.sample(places, 2)
            yield "".join([words[:i] + words[i + 1:], words[:i] + [words[j]] + words[i + 1:], words[:i] + [words[j], " "] + words[i:]][chance.randrange(3)])

    def compare(self, files, main, texts, messages, between="|"):
        """The original and the translation print the same for the texts, joined with the sign between; gives what they print for each. Each message occurs."""
        expected, = self.original(files, main, [between.join(texts)], NOTATION)
        got = self.run_checked(self.program(*files), input=between.join(texts))
        parts, found = expected.split("----\n"), got.split("----\n")
        self.assertEqual(len(parts), len(texts))
        for message in messages:
            self.assertTrue(any(message in part for part in parts), message)
        self.assertEqual([(t[-600:], a, b) for t, a, b in zip(texts, parts, found) if a != b][:1], [])
        self.assertEqual(got, expected)
        return parts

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
        texts = [whole, "", "theory NBG;", header + "\ntheorem", "\n".join([header, theorems[0], theorems[0]])]
        for theorem in theorems:
            if len(theorem) < 1000:    # the long ones are in the whole file
                texts += [header + "\n" + t for t in self.with_a_changed_word(theorem, 300 // len(theorems))]
        files = [f"program/nbgt/nbgt_{f}.ML" for f in ("pedestal", "deduction", "print", "reader")] + ["tests/nbgt_reader_main.ML"]
        self.compare(files, "NBGTReaderMain.main", texts, ("expected ", "is taken", "the premise is", "the reason proves", "no hypothesis", "free names"))

    def test_reader_and_printer_of_the_terms_of_mktd3(self):
        """The translated reader and printer give back the theorems of MKTD3 as the kernel prints them, and refuse a changed text with the same message"""
        export = self.folder / "theorems.txt"
        self.run_checked("poly", "-q", "--error-exit", "--use", "mktd3/theories/export_theory_file.ML", cwd=ROOT / "program", input="",
                         env={**os.environ, "OBELISK_THEORY_EXPORT": str(export)})
        _, *blocks = re.split(r"\n\n(?=Thm )", export.read_text())
        self.assertGreater(len(blocks), 800)
        names = ["Thm t : (Pi (\\Gamma_1 : Class) -> A_{ij}) := (fn (x y : A) (A_{ij} : W) => let val W : Nat = 2 in (W, x) end);", "Thm t : A_{i := 0;", "Thm t : \\foo := 0;",
                 "Thm t : LargeType 12 := (SmallType 3 SetSort);", "Thm t : (nat_rec 1 2 3 4) := (succ 5);", "Thm t : % := 0;", "Thm t : (Pi () -> A) := 0;", "Thm t", "Thm t : (A B", ""]
        chance = random.Random(3)
        short = [b for b in blocks if len(b) < 1000]
        texts = ["\n".join(blocks[::9]), *names] + [t for b in chance.sample(short, 60) for t in self.with_a_changed_word(b, 5, chance)]
        # [WHY] the signs of Greek letters are translated too: DisplayName.check needs the list of their names
        files = [f"program/{f}.ML" for f in ("shared/libs/unicodedefs", "shared/libs/display_name", "mktd3/pedestal/dependent_syntax", "mktd3/theories/theory_reader")]
        parts = self.compare([*files, "tests/mktd3_term_reader_main.ML"], "TermReaderMain.main", texts,
                             ("expected ", "end of text", "unexpected character", "Greek"))
        self.assertEqual(parts[0], "\n".join(blocks[::9]) + "\n")

    def test_statements_of_base(self):
        """The translated parser, definitions and printer of BASE give the same formulas as the originals: for the library, and for texts with one word changed"""
        library = [(ROOT / f"program/base/theories/{name}.base").read_text() for name in ("basic", "pairs", "sets", "existence", "products", "relations", "functions", "numbers")]
        blocks = [b for text in library for b in re.split(r"\n(?=(?:theorem|lemma|axiom|define|predicate) )", re.sub(r" *#.*", "", text))[1:]]
        chance = random.Random(4)
        texts = library + ["", "theory NBG;", "theory BASE; theorem t : x % x", "theory BASE;\ntheorem t : x = x by h;", "theory BASE;\ndefine union(a) := a;", 'theory BASE;\nuse "a']
        texts += ["theory BASE;\n" + t for b in chance.sample([b for b in blocks if len(b) < 1500], 60) for t in self.with_a_changed_word(b, 5, chance)]
        files = [f"program/shared/libs/{f}.ML" for f in ("unicodedefs", "notation", "display_name", "marked_names")]
        files += [f"program/base/{f}.ML" for f in ("base_pedestal", "base_deduction", "base_theorems", "base_print", "class_prover", "base_library", "base_syntax")]
        parts = self.compare([*files, "tests/base_syntax_main.ML"], "BaseSyntaxMain.main", texts,
                             ("expected ", "is not in the language", "the name of a file has no end", "free names in", "no definition of", "arguments of", "already used"), "$")
        self.assertEqual(sum(len(re.findall(r"^\d+ (?:theorem|lemma|axiom) ", part, re.M)) for part in parts[:len(library)]),
                         sum(len(re.findall(r"^(?:theorem|lemma|axiom) ", text, re.M)) for text in library))

    def test_statements_of_mktds(self):
        """The same for MKTDS. The symbols that the libraries in Standard ML define get other definitions here, with as many arguments."""
        files = sorted((ROOT / "program/mktds").glob("*.mktds"), key=lambda f: (f.stem != "library", f.stem))
        library = [f.read_text() for f in files]
        bare = re.sub(r"(?s)\bproof\b.*?\nqed", "", re.sub(r'#.*|"[^"]*"', "", "".join(library)))
        symbols = {}
        for m in re.finditer(r"\b([A-Za-z]\w*)\(", bare):
            depth, commas, i = 1, 0, m.end()
            while depth:
                depth += (bare[i] in "([{") - (bare[i] in ")]}")
                commas += bare[i] == "," and depth == 1
                i += 1
            symbols[m[1]] = commas + 1
        system = re.findall(r'\("(\w+)", \[', (ROOT / "program/mktds/mktds_pedestal.ML").read_text())
        for name in {*system, *re.findall(r"definition (\w+)", bare)}:
            symbols.pop(name, None)
        given = "theory MKTDS;\n"
        for name, n in sorted(symbols.items()):
            letters = [chr(65 + i) for i in range(n)]
            body = " /\\ ".join(f"{a} = {a}" for a in letters) if re.match("is|has|prove|Prove|refute", name) else "{x | " + " \\/ ".join(f"x in {a}" for a in letters) + "}"
            given += f'definition {name}({", ".join(letters)}) "a symbol of a library in Standard ML" : {body};\n'
        blocks = [b for text in library for b in re.split(r"\n(?=(?:theorem|scheme|definition|discouraged) )", re.sub(r"(?m)#.*$", "", text))[1:]]
        library.insert(1, given)
        chance = random.Random(5)
        texts = library + ["", "theory NBG;", 'theory MKTDS;\nuse "a', "theory MKTDS;\nlemma", "theory MKTDS;\ndiscouraged theorem"]
        texts += ["theory MKTDS;\n" + t for b in blocks for t in self.with_a_changed_word(re.sub(r"(?s)\nproof\b.*\nqed", "\nproof qed", b), 8, chance)]
        sources = [f"program/shared/libs/{f}.ML" for f in ("unicodedefs", "notation", "display_name")]
        sources += [f"program/mktds/mktds_{f}.ML" for f in ("pedestal", "print", "deduction", "syntax")]
        parts = self.compare([*sources, "tests/mktds_syntax_main.ML"], "MKTDSSyntaxMain.main", texts,
                             ("expected, but there is", "is a symbol already", "arguments", "a theorem has no metavariable", "begins with a small letter"), "$")
        self.assertNotIn("refused", "".join(parts[:len(library)]))

    def test_refused(self):
        for text, reason in [("val r = ref 0\nfun f x = !x\nval a = f r", "something else than a variable"), ("val r = [ref 0]", "a reference that is passed on"),
                             ("fun f x = while x do ()", "while"), ("val n = ~1", "a negative number"),
                             ("fun f x = x + \"a\"", "string is not int"), ("fun f x = x x", "a type that contains itself"),
                             ("fun f a = let fun same x y = x = y in (same 1 2, same \"a\" \"b\") end", "is not"),
                             ("datatype t = C of int -> int\nfun f (x : t) y = x = y", "= at the type"),
                             ("fun main s = G.f s ^ s\nfunctor G () = struct fun f x = x end", "`main` gives"), ("fun main s = if s = \"\" then raise Empty else s", "`main` gives"), ("functor F () = struct end", "functor")]:
            with self.subTest(text), self.assertRaisesRegex(Refused, reason):
                translate([text], self.folder)


if __name__ == "__main__":
    unittest.main()
