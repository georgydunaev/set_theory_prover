"""No new statement with more than 160 symbols (tools/check_statement_sizes.py; operator, 2026-12-24)."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import check_statement_sizes as sizes
import theorem_size_median

# [WHY] The published statements are checked by the site run after its export (tools/regen_site_detached.sh); a test in the
# gate, which runs beside the export, reads those of the previous run (#8529).


class StatementSizes(unittest.TestCase):
    def test_what_a_symbol_is(self):
        self.assertEqual(sizes.size("\u2200(x:Class) (x \u2208 def_a \u27f6 f(x', 12) = \u2205)"), 20)

    def test_entries_of_an_outline(self):
        text = "# comment\n\n# = Heading\n\nThm Schema thm_a (x : X)   # proof\n  a =\n    b\nDef d\n  c\n"
        self.assertEqual([(k, n, sizes.size(s)) for k, n, s in sizes.outline_statements(text)], [("Thm", "thm_a", 3), ("Def", "d", 1)])

    def test_a_rule_below_its_type_or_connective_is_an_entry(self):
        text = "TypeDeclaration Sum\n  Sum.intro.1  a b\nSymb   implication\n  P \u27f6 Q\n  # comment\n  impI   P\n  iffE2  P Q\n"
        self.assertEqual([(k, n, sizes.size(s)) for k, n, s in sizes.outline_statements(text)],
                         [("TypeDeclaration", "Sum", 0), ("Rule", "Sum.intro.1", 2), ("Symb", "implication", 3), ("Rule", "impI", 1), ("Rule", "iffE2", 2)])

    def test_a_large_statement_is_found_in_every_format(self):
        with tempfile.TemporaryDirectory() as folder:
            folder = Path(folder)
            (folder / "MKTD1A_outline.txt").write_text("Def exact\n  " + "x " * 160 + "\nDef monster\n  " + "x " * 161 + "\n")
            (folder / "ZFCT_library.json").write_text(json.dumps({"records": [{"kind": "Thm", "name": "big", "statement": "x " * 200}]}))
            new, small = sizes.findings(sizes.statements(folder), {("MKTD1A", "gone")})
        self.assertEqual(new, {("MKTD1A", "monster"): 161, ("ZFCT", "big"): 200})
        self.assertEqual(small, [("MKTD1A", "gone")])

    def test_each_equation_of_a_record_counts_alone(self):
        self.assertEqual(sizes.top_level("a : N \u22a2 f(a) \u2261 a : N; g(x; y) : N"), ["a : N \u22a2 f(a) \u2261 a : N", " g(x; y) : N"])
        with tempfile.TemporaryDirectory() as folder:
            records = [{"kind": "Def", "name": "f", "statement": "x " * 100 + "; " + "y " * 100},
                       {"kind": "Def", "name": "g", "statement": "x " * 10 + "; " + "y " * 170}]
            (Path(folder) / "ZFCT_library.json").write_text(json.dumps({"records": records}))
            self.assertEqual(sizes.findings(sizes.statements(Path(folder)), set())[0].keys(), {("ZFCT", "g")})

    def test_median_is_that_of_the_theorems(self):
        rows = [(1, "Thm", "a"), (2, "Lem", "b"), (7, "Thm", "c"), (6, "Def", "d"), (9, "Axm", "e")]
        self.assertEqual(theorem_size_median.summary(rows), (3, 2, [(9, "Axm", "e"), (7, "Thm", "c")]))

    def test_a_system_without_a_section_comes_last(self):
        found = theorem_size_median.by_system([("MKTD1B", "Thm", "a", 3), ("ZFCT", "Def", "b", 4), ("ZFCT", "Hdr", "c", 5)])
        self.assertEqual(list(found.items()), [("ZFCT", [(4, "Def", "b")]), ("MKTD1B", [(3, "Thm", "a")])])


if __name__ == "__main__":
    unittest.main()
