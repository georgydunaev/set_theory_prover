"""tools/library_outlines.py: the outlines of the theories of texts/, here of two small libraries."""
import re
import sys
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "tools"))
import library_outlines

SPEC = """@ One | One | base
A comment, see https://example.org/a.
# Chapter
base/pairs | Pairs

@ Two | Two | more
# Chapter
more/uses | Uses
"""
PAIRS = f'''# texts/base/pairs.obt
# Said of the file.
#
# Not on the page.
use "{REPO}/program/mktd3/theories/mktd3_types.obt";

# the same element
abbrevFm Same (A : type) (x : A) (y : A) := (Id A x y) ;
Schema same (A : type) (x : A) : (Same A x x) :=
  (refl A x) ;
'''
USES = '''use "../base/pairs.obt";
Schema again (A : type) (x : A) : (Same A x x) := (same A x) ;
'''


class LibraryOutlines(unittest.TestCase):
    def test_rows_links_and_files_without_a_chapter(self):
        with tempfile.TemporaryDirectory() as folder:
            texts = Path(folder) / "texts"
            for name, text in (("base/pairs", PAIRS), ("base/new_file", USES.replace("../base/", "")), ("more/uses", USES)):
                path = texts / (name + ".obt")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            made = library_outlines.Outlines(SPEC, texts, folder)
            one, two = [made.page(library) for library in made.libraries]
        self.assertEqual(re.findall(r'<span id="([^"]+)"><span class="ol-num">([\d.]+) ', one), [("Same", "1.1"), ("same", "1.2"), ("again", "2.1")])
        self.assertIn(library_outlines.REST + " (1)", one)
        self.assertIn("# Said of the file.", one)
        self.assertNotIn("Not on the page", one)
        self.assertIn('  <span class="ol-comment"># the same element</span>', one)
        self.assertIn('<a class="ol-name" href="../texts/base/pairs.html#L9">same</a>', one)
        self.assertIn('href="../texts/base/pairs.html#L10" data-last="L10"', one)
        self.assertIn('href="#Same"', one)
        self.assertIn('href="../MKTD3/outline.html"', one)
        self.assertIn('href="../One/outline.html#Same"', two)
        self.assertNotIn('href="@', one + two)

    def test_the_list_of_the_libraries_can_be_read(self):
        found = library_outlines.libraries(library_outlines.SPEC.read_text(encoding="utf-8"), library_outlines.TEXTS)
        self.assertEqual([library.folder for library in found], ["Analysis", "FunctionalAnalysis", "DifferentialGeometry"])


if __name__ == "__main__":
    unittest.main()
