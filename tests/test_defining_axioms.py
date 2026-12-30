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
import non_defining_axioms

FOLDERS = {"MKTD1A": ["mktd1"], "MKTD2": ["mktd3"], "MKTD3": ["mktd3"]}      # program/<name in small letters>/, if not said here


class DefiningAxioms(unittest.TestCase):
    def test_the_axioms_of_the_file_exist(self):
        systems = re.split(r"^@ (\w+)$", (REPO / non_defining_axioms.SOURCE).read_text(encoding="utf-8"), flags=re.M)[1:]
        self.assertTrue(systems)
        for system, part in zip(systems[::2], systems[1::2]):
            folders = [REPO / "program" / f for f in FOLDERS.get(system, [system.lower()])]
            text = "\n".join(p.read_text(encoding="utf-8") for folder in folders for p in [*sorted(folder.rglob("*")), REPO / f"program/obt/{system.lower()}.obt"]
                             if p.exists() and p.suffix in (".ML", ".mktd1", ".mktd3", ".obt"))
            for line in part.splitlines():
                if line and not line.startswith(("#", "background:")):
                    rows, symbol = line.split("|")[0].split(":")
                    self.assertEqual(len(symbol.split()), 1, line)
                    for row in rows.split():
                        name = re.escape(row.removesuffix(".typing").rstrip("*")) + ("" if row.endswith("*") else r"\b")
                        self.assertRegex(text, r"\b" + name, f"{system}: {row}")

    def test_the_lists_of_axioms_without_a_symbol_are_current(self):
        for path, text in non_defining_axioms.files().items():
            self.assertEqual(path.read_text(encoding="utf-8"), text, "run python3 tools/non_defining_axioms.py")
        self.assertEqual({p.name for p in (REPO / non_defining_axioms.FOLDER).iterdir()}, {p.name for p in non_defining_axioms.files()})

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
