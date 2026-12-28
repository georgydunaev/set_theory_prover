"""Every pedestal statement the book cites exists (foundations, macro \\pedestalstmt{NAME}).

\\pedestalstmt{NAME} inputs foundations/generated/latex/NAME.tex, which the MKTD1A export writes for
each index entry. A renamed entry left the book citing a name that no longer exists, and the
book's PDF build stopped (2026-12-16, axm_right_in_sound and axm_size_limitation). This test
fails at once instead: NAME must be an entry of program/mktd1/library/entries.ML and its
generated file must exist.
"""
import os
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BOOK = os.path.join(os.path.dirname(ROOT), "foundations")
ENTRIES = os.path.join(ROOT, "program", "mktd1", "library", "entries.ML")
sys.path.insert(0, os.path.join(ROOT, "tools"))
from check_references import check_file  # noqa: E402

CITE = re.compile(r"\\pedestalstmt\{([A-Za-z0-9_]+)\}")


def book_sources():
    out = subprocess.run(["git", "-C", BOOK, "ls-files", "*.tex"], capture_output=True,
                         text=True, check=True).stdout.split()
    return [f for f in out if not f.startswith("generated/")]


def citations():
    cited = {}
    for f in book_sources():
        text = open(os.path.join(BOOK, f), encoding="utf-8", errors="replace").read()
        text = re.sub(r"(?<!\\)%.*", "", text)
        for name in CITE.findall(text):
            cited.setdefault(name, f)
    return cited


class NamesWithoutPage(unittest.TestCase):
    def test_a_name_that_exists_only_in_the_code_is_reported(self):
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "chapter.tex")
            with open(path, "w", encoding="utf-8") as f:
                f.write("\\texttt{thm\\_in\\_code}\n\\texttt{lem\\_absent} and \\texttt{lem\\_shown}, DefGen\n% thm_in_code\n")
            known = {"thm_in_code", "DefGen"}
            found = check_file(path, {}, known, published={"lem_shown"})
            self.assertEqual([(1, "thm_in_code"), (2, "lem_absent")], [(line, text.split()[0]) for line, text in found])
            self.assertEqual([], check_file(path, {}, known))   # a document of this repository may name code


@unittest.skipUnless(os.path.isdir(os.path.join(BOOK, ".git")), "foundations is not next to this repository")
class BookCitations(unittest.TestCase):
    def test_cited_names_are_entries(self):
        entries = set(re.findall(r'\(\s*"([a-z0-9_]+)"\s*,', open(ENTRIES, encoding="utf-8").read()))
        unknown = sorted("%s (%s)" % (n, f) for n, f in citations().items() if n not in entries)
        self.assertEqual(unknown, [], "cited in the book but not an entry of entries.ML")

    def test_cited_names_have_generated_files(self):
        latex = os.path.join(BOOK, "generated", "latex")
        missing = sorted("%s (%s)" % (n, f) for n, f in citations().items()
                         if not os.path.isfile(os.path.join(latex, n + ".tex")))
        self.assertEqual(missing, [], "no generated file in foundations/generated/latex")


    def test_pictures_are_taken(self):
        """Every \\outlinepicture of the book is one that tools/book_pictures.py takes, and its file exists."""
        used = set()
        for f in book_sources():
            text = re.sub(r"(?<!\\)%.*", "", open(os.path.join(BOOK, f), encoding="utf-8", errors="replace").read())
            used |= set(re.findall(r"\\outlinepicture\{[\d.]+\}\{(\w+)\}", text))
        tool = open(os.path.join(ROOT, "tools", "book_pictures.py"), encoding="utf-8").read()
        taken = set(re.findall(r'^    \("(\w+)", "MKTD', tool, re.M))
        files = {n for n in taken if os.path.isfile(os.path.join(BOOK, "generated", "pictures", n + ".png"))}
        self.assertEqual(used, taken, "the pictures used in the book and those that the tool takes")
        self.assertEqual(files, taken, "no file in foundations/generated/pictures")


if __name__ == "__main__":
    unittest.main()
