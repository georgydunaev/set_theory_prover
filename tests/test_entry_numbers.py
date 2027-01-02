"""Stable references for MKTD1A entries across the prover, book and website."""
import re
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import entry_numbers as E  # noqa: E402

NAMES = {"def_a": "3.10", "thm_b": "3.11", "axm_c": "5.01", "thm_d": "5.02"}


def pairs(text):
    _, _, ps, unpaired = E.scan(text, NAMES)
    return [(n.group(0), name) for n, name in ps], [n.group(0) for n in unpaired]


class Forms(unittest.TestCase):
    def test_number_then_name(self):
        for text in ["3.10 def_a", "3.10 `def_a`", "`3.10` `def_a`", "3.10 (`def_a`)",
                     "3.10 #def_a", "3.10~\\texttt{def\\_a}", "\\texttt{3.10}~\\texttt{def\\_a}",
                     "3.10   Def def_a"]:
            self.assertEqual(pairs(text), ([("3.10", "def_a")], []), text)

    def test_name_then_number(self):
        for text in ["def_a (3.10)", "`def_a` (entry 3.10)", "\\texttt{def\\_a} (3.10)",
                     "`def_a` `3.10`", "@ def_a | 3.10", "<<def_a|entry 3.10>>",
                     '<a href="../MKTD1A/definitions/def_a.html"><code>3.10</code></a>',
                     "(def_a, 3.10)", "(`def_a`, `3.10`)", "`def_a` (`3.10`)",
                     "\\texttt{def\\_a} (\\texttt{3.10})", "(\\texttt{def\\_a}, \\texttt{3.10})"]:
            self.assertEqual(pairs(text), ([("3.10", "def_a")], []), text)

    def test_name_space_number(self):
        for text in ["(def_a 3.10)", 'htCode "def_a" ^ " 3.10"', '("def_a", "Omnis (3.10)")',
                     '("def_a", "Entry 3.10")']:
            self.assertEqual(pairs(text), ([("3.10", "def_a")], []), text)
        # the number after a name belongs to the next name when that one is adjacent
        self.assertEqual(pairs("3.10 def_a 3.11 thm_b")[0], [("3.10", "def_a"), ("3.11", "thm_b")])

    def test_lists_are_not_guessed(self):
        # one name before a list of numbers: no pair, both numbers need their names
        self.assertEqual(pairs("`axm_c` and `thm_d` (5.01, 5.02)")[0], [])
        # a comma form yields to the adjacent one
        self.assertEqual(pairs("(`def_a` `3.10`, `thm_b` `3.11`)")[0],
                         [("3.10", "def_a"), ("3.11", "thm_b")])
        self.assertEqual(pairs("3.10 def_a, 3.11 thm_b")[0], [("3.10", "def_a"), ("3.11", "thm_b")])

    def test_not_entry_numbers(self):
        for text in ["version 1.2.03", "2026-12-03", "x3.10", "#item-3.10", "3.100.1", "a/3.10"]:
            self.assertEqual(pairs(text), ([], []), text)

    def test_ranges(self):
        self.assertEqual(pairs("3.10 def_a–3.11 thm_b")[0], [("3.10", "def_a"), ("3.11", "thm_b")])
        self.assertEqual(pairs("3.10--3.11")[1], ["3.10", "3.11"])

    def test_data(self):
        plain, _, _, unpaired = E.scan('item_id = "3.10"', NAMES)
        self.assertTrue(E.is_data(plain, unpaired[0]))
        plain, _, _, unpaired = E.scan("entry 3.10 here", NAMES)
        self.assertFalse(E.is_data(plain, unpaired[0]))


class Table(unittest.TestCase):
    def test_numbers_are_positions(self):
        t = E.parse_order([(3, "def_a\n\nthm_b\n"), (5, "axm_c\n")])
        self.assertEqual(t, {"def_a": "3.01", "thm_b": "3.02", "axm_c": "5.01"})

    def test_model_links_use_known_names(self):
        names = E.table()
        papers = (
            list((ROOT / "docs/reference/syntaxes").glob("*_syntax.tex"))
            + list((ROOT / "docs/reference/rules").glob("*_rules.tex"))
            + list((ROOT / "docs/reference/models").glob("*_model.tex"))
        )
        for paper in papers:
            text = paper.read_text()
            for name in re.findall(r"\\indexentry\{([a-z][a-z0-9_]+)\}", text):
                self.assertIn(name, names, paper)
        preamble = (ROOT / "docs/reference/article_preamble.tex").read_text()
        self.assertRegex(preamble, r"\\newcommand\{\\indexentry\}.*\\nolinkurl\{#1\}")


class Tree(unittest.TestCase):
    def test_check_is_clean(self):
        r = subprocess.run([sys.executable, str(ROOT / "tools/entry_numbers.py")],
                           capture_output=True, text=True, timeout=300)
        self.assertEqual(r.returncode, 0, r.stdout[-4000:] + r.stderr[-2000:])



class NoRangesOfNames(unittest.TestCase):
    """The entries had numbers once; between two names a range says nothing (GitHub #134)."""

    def test_ranges(self):
        name = r"\b(?:axm|def|lem|rul|stm|thm)_[a-z0-9_]+"
        ranges = [f"{path.relative_to(ROOT)}: {found}" for path in sorted((ROOT / "program").rglob("*.ML"))
                  for found in re.findall(name + r"(?:-|\.\.)" + name, path.read_text(encoding="utf-8"))]
        self.assertEqual(ranges, [])


class NamesOnSymbolPages(unittest.TestCase):
    """Every entry that the hand-written symbol pages of MKTD1A name is published (GitHub #127)."""

    def test_names(self):
        program = ROOT / "program/mktd1"
        published = {line.strip() for f in program.glob("library/order_sec*.txt")
                     for line in f.read_text(encoding="utf-8").splitlines()}
        for page in ("symbol_pages.ML", "symbol_ontology_registry.ML"):
            text = (program / "site" / page).read_text(encoding="utf-8")
            # A def_ name can also be a value of the sources (def_pr1_cert), so it counts only where an entry is meant.
            named = set(re.findall(r"\b(?:axm|thm|rul|stm|lem)_[a-z0-9_]+", text))
            named |= set(re.findall(r'\b(?:ref|rel)_entry "(\w+)"', text))
            named |= {n for laws in re.findall(r"laws = \[([^\]]*)\]", text) for n in re.findall(r'"(\w+)"', laws)}
            self.assertGreater(len(named), 50)
            self.assertEqual(sorted(named - published), [], page)


if __name__ == "__main__":
    unittest.main()
