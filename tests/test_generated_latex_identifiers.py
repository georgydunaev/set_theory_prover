"""Generated kernel statements contain no bare multi-letter identifiers (#8202).

ast_linked_printer.ML prints a word through the word-symbol table in
html_common.ML. A defined symbol missing from that table is emitted as raw math
text, which TeX sets as a product of italic letters ("MTail" -> M*T*a*i*l).
Variables are single letters with optional digits, so any remaining run of two
or more letters is an unregistered symbol or a leaked machine name.
"""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LATEX_DIR = ROOT.parent / "foundations" / "generated" / "latex"

# Commands whose argument is typeset upright; their contents are not identifiers.
TEXT_COMMANDS = r"mathrm|mathsf|mathbf|mathit|text|texttt|textsf|textrm|operatorname|href"


def bare_identifiers(statement: str) -> list:
    s = statement
    previous = None
    while previous != s:  # nested arguments, e.g. \mathsf{class\text{-}function}
        previous = s
        s = re.sub(r"\\(?:%s)\{[^{}]*\}" % TEXT_COMMANDS, " ", s)
    s = re.sub(r"\\[A-Za-z]+", " ", s)
    return re.findall(r"(?<![A-Za-z0-9_])[A-Za-z]{2,}[A-Za-z0-9_]*", s)


class GeneratedLatexIdentifiers(unittest.TestCase):
    def test_helper(self):
        self.assertEqual(bare_identifiers(r"\mathrm{MTail} (t , c)"), [])
        self.assertEqual(bare_identifiers(r"\mathsf{class\text{-}function} (F)"), [])
        self.assertEqual(bare_identifiers(r"MTail (t , c)"), ["MTail"])
        self.assertEqual(bare_identifiers(r"\forall (dg3810 : \mathsf{Class})"), ["dg3810"])

    def test_statements(self):
        if not LATEX_DIR.is_dir():
            self.skipTest(f"{LATEX_DIR} not present")
        failures = []
        for path in sorted(LATEX_DIR.glob("[a-z]*.tex")):
            body = "".join(line for line in path.read_text().splitlines(True)
                           if not line.startswith("%"))
            found = sorted(set(bare_identifiers(body)))
            if found:
                failures.append(f"{path.name}: {', '.join(found)}")
        self.assertEqual(failures, [], "bare identifiers in generated statements:\n" + "\n".join(failures))


if __name__ == "__main__":
    unittest.main()
