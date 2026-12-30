"""The names in docs/reference/defining_axioms.txt and in the lines "# Defining SYMBOL: LAW, LAW" of texts/ exist (decision systems/defining-axioms).

Looked up in the sources, without Poly/ML. That every axiom has a symbol, or is said to have none, is checked when the outlines are
rendered (program/shared/html/defining_axioms.ML).
"""
import re
import sys
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "tools"))
import library_outlines

SOURCES = {"MKTD1A": ("program/mktd1", ("*.ML", "*.mktd1")), "MKTD3": ("program/mktd3", ("*.ML", "*.mktd3", "*.obt"))}


class DefiningAxioms(unittest.TestCase):
    def test_the_axioms_of_the_file_exist(self):
        systems = re.split(r"^@ (\w+)$", (REPO / "docs/reference/defining_axioms.txt").read_text(encoding="utf-8"), flags=re.M)[1:]
        self.assertEqual(sorted(systems[::2]), sorted(SOURCES))
        for system, part in zip(systems[::2], systems[1::2]):
            folder, kinds = SOURCES[system]
            text = "\n".join(p.read_text(encoding="utf-8") for kind in kinds for p in sorted((REPO / folder).rglob(kind)))
            for line in part.splitlines():
                if line and not line.startswith(("#", "background:")):
                    rows, symbol = line.split(":")
                    self.assertEqual(len(symbol.split()), 1, line)
                    for row in rows.split():
                        name = re.escape(row.rstrip("*")) + ("" if row.endswith("*") else r"\b")
                        self.assertRegex(text, r"\b" + name, f"{system}: {row}")

    def test_the_laws_named_in_the_texts_exist(self):
        found = 0
        for path in sorted((REPO / "texts").rglob("*.obt")):
            text = path.read_text(encoding="utf-8")
            for symbol, laws in library_outlines.defining(text).items():
                found += 1
                self.assertRegex(text, rf"\b{symbol}\b", path.name)
                for law in laws:
                    self.assertRegex(text, rf"(?m)^(?:Thm|Schema|Axm) +{law}\b", f"{path.name}: {law}")
        self.assertTrue(found)


if __name__ == "__main__":
    unittest.main()
