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

GENERATED = ROOT.parent / "obeliskproofassistant.github.io/generated"


class StatementSizes(unittest.TestCase):
    def test_what_a_symbol_is(self):
        self.assertEqual(sizes.size("\u2200(x:Class) (x \u2208 def_a \u27f6 f(x', 12) = \u2205)"), 20)

    def test_entries_of_an_outline(self):
        text = "# comment\n\n# = Heading\n\nThm Schema thm_a (x : X)   # proof\n  a =\n    b\nDef d\n  c\n"
        self.assertEqual([(k, n, sizes.size(s)) for k, n, s in sizes.outline_statements(text)], [("Thm", "thm_a", 3), ("Def", "d", 1)])

    def test_a_large_statement_is_found_in_every_format(self):
        with tempfile.TemporaryDirectory() as folder:
            folder = Path(folder)
            (folder / "MKTD1A_outline.txt").write_text("Def exact\n  " + "x " * 160 + "\nDef monster\n  " + "x " * 161 + "\n")
            (folder / "ZFCT_library.json").write_text(json.dumps({"records": [{"kind": "Thm", "name": "big", "statement": "x " * 200}]}))
            new, small = sizes.findings(sizes.statements(folder), {("MKTD1A", "gone")})
        self.assertEqual(new, {("MKTD1A", "monster"): 161, ("ZFCT", "big"): 200})
        self.assertEqual(small, [("MKTD1A", "gone")])

    def test_median_is_that_of_the_theorems(self):
        rows = [(1, "Thm", "a"), (2, "Lem", "b"), (7, "Thm", "c"), (6, "Def", "d"), (9, "Axm", "e")]
        self.assertEqual(theorem_size_median.summary(rows), (3, 2, [(9, "Axm", "e"), (7, "Thm", "c")]))

    def test_published_outlines(self):
        if not GENERATED.is_dir():
            self.skipTest("the site repository is not beside this one")
        new, _ = sizes.findings(sizes.statements(GENERATED), sizes.known())
        self.assertEqual(new, {}, f"more than {sizes.LIMIT} symbols")


if __name__ == "__main__":
    unittest.main()
