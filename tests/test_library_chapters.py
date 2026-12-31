"""Each theory file of a library has a chapter in docs/reference/library_outlines.txt.

It takes a second, so tools/changed_checks.py runs it for every change: whoever adds a theory file reads here what is missing.
The library over MKTDS is left out: only the export, which loads all of MKTDS, knows which of its files have rows.
"""
import contextlib
import io
from pathlib import Path
import sys
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "tools"))
import library_outlines

# Folders of texts/ that are no library: proofs over ZFCT, and the thesis of the author (memories/G/theory_texts.md).
NO_LIBRARY = {"continuum_hypothesis", "schroedinger"}


def without_a_chapter(spec, texts):
    """The files that tools/library_outlines.py puts into the chapter REST, and the lines whose file does not exist."""
    said = io.StringIO()
    with contextlib.redirect_stdout(said):
        found = library_outlines.libraries(spec, texts)
    rest = [name for library in found for title, files in library.chapters if title == library_outlines.REST for name, _ in files]
    return rest, [line for line in said.getvalue().splitlines() if "no such file" in line]


class LibraryChapters(unittest.TestCase):
    def test_every_theory_file_has_a_chapter(self):
        rest, gone = without_a_chapter(library_outlines.SPEC.read_text(encoding="utf-8"), library_outlines.TEXTS)
        self.assertEqual(rest, [], 'without a chapter: add a line "FOLDER/FILE | Title" to docs/reference/library_outlines.txt, '
                                   "after the files that the file uses")
        self.assertEqual(gone, [], "docs/reference/library_outlines.txt names files that do not exist")

    def test_every_folder_of_texts_belongs_to_a_library(self):
        found = library_outlines.libraries(library_outlines.SPEC.read_text(encoding="utf-8"), library_outlines.TEXTS)
        named = {folder for library in found for folder in library.texts} | NO_LIBRARY
        folders = {path.parent.relative_to(library_outlines.TEXTS).as_posix() for path in library_outlines.TEXTS.rglob("*.obt")}
        self.assertEqual(sorted(folders - named), [], "a new folder of texts/: name it in docs/reference/library_outlines.txt or in NO_LIBRARY")

    def test_a_new_and_a_deleted_file_are_noticed(self):
        spec = "@ One | One | base\n# Chapter\nbase/old | Old\nbase/gone | Gone\n"
        with tempfile.TemporaryDirectory() as folder:
            (Path(folder) / "base").mkdir()
            for name in ("old", "new"):
                (Path(folder) / "base" / f"{name}.obt").write_text("", encoding="utf-8")
            rest, gone = without_a_chapter(spec, folder)
        self.assertEqual(rest, ["base/new"])
        self.assertEqual(gone, ["library_outlines: One: no such file: base/gone"])


if __name__ == "__main__":
    unittest.main()
