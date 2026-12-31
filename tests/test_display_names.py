"""Names of variables that are written like LaTeX, as \\Gamma_1 and A_{ij} (program/shared/libs/display_name.ML, #8606).

tests/display_names.ML: the grammar, what is shown, what is refused, the ASCII parser. tests/latex_names.ML: the LaTeX of
old names and of the sort Truth. tests/display_names_pages.ML: the .mktd1 reader and the printer of the pages, in the saved
state of the library."""
import os
import subprocess
import sys
import unittest

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import peg  # noqa: E402
FILES = ["mktd1/pedestal/00_preamble.ML", "mktd1/pedestal/01_core_ast.ML", "mktd1/pedestal/02_globvars.ML",
         "mktd1/pedestal/03_printers.ML", "mktd1/pedestal/04_subst.ML", "shared/libs/display_name.ML",
         "mktd1/ansii_parser.ML"]


class TestDisplayNames(unittest.TestCase):
    def check(self, command, folder, wanted):
        run = subprocess.run(command, cwd=os.path.join(ROOT, folder), stdin=subprocess.DEVNULL, capture_output=True,
                             text=True, timeout=1800)
        out = run.stdout + run.stderr
        self.assertEqual(run.returncode, 0, out[-3000:])
        self.assertIn(wanted, out, "\n".join(line for line in out.splitlines() if "FAILED" in line) or out[-3000:])

    def without_library(self, test, wanted):
        self.check(["poly", "-q", "--error-exit", "--maxheap", "1500"] + [a for f in FILES + [test] for a in ("--use", f)] +
                   ["--eval", "OS.Process.exit OS.Process.success"], "program", wanted)

    def test_grammar_display_and_parser(self):
        self.without_library("../tests/display_names.ML", "display_names: OK")

    def test_latex_of_names(self):
        self.without_library("../tests/latex_names.ML", "latex_names: OK")

    def test_published_grammar(self):
        grammar = peg.Grammar(os.path.join(ROOT, "docs", "reference", "syntaxes", "grammars", "mktd1.peg"))
        text = "theory MKTD1A; lemma l : forall %s. x = x /\\ x = x \\/ Top proof show Top by top; qed;"
        for name in ("\\Gamma", "\\Gamma_1", "\\Gamma_{12}", "A_{ij}", "A_{1}", "u_0"):
            grammar.check(text % name)
        for name in ("\\Gamma_{1}", "\\Gamma_", "A_{}", "A_{i,j}", "\\Gamma_{a"):
            with self.subTest(name), self.assertRaises(peg.Refused):
                grammar.check(text % name)

    def test_reader_and_pages(self):
        subprocess.run(["bash", "tools/heap_debug.sh", "save"], cwd=ROOT, check=True, capture_output=True, timeout=1800)
        self.check(["bash", "tools/heap_debug.sh", "gen", os.path.join(ROOT, "tests", "display_names_pages.ML")], ".",
                   "display_names_pages: OK")


if __name__ == "__main__":
    unittest.main()
