"""Every pedestal statement the book cites exists (foundations, macro \\pedestalstmt{NAME}).

\\pedestalstmt{NAME} inputs foundations/generated/latex/NAME.tex, which the MKTD1 export writes for
each index entry. A renamed entry left the book citing a name that no longer exists, and the
book's PDF build stopped (2026-12-16, axm_right_in_sound and axm_size_limitation). This test
fails at once instead: NAME must be an entry of program/mktd1/library/entries.ML and its
generated file must exist.
"""
import os
import re
import subprocess
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BOOK = os.path.join(os.path.dirname(ROOT), "foundations")
ENTRIES = os.path.join(ROOT, "program", "mktd1", "library", "entries.ML")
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


if __name__ == "__main__":
    unittest.main()
