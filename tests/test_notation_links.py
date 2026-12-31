"""Where the signs of an outline may lead (class Outline of tools/check_notation_links.py): to a row, or to a page that exists."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from check_notation_links import Outline  # noqa: E402

ROW = '<span id="Ctx">Ctx</span> <a class="sym-link" data-symbol-page="symbols/ctx.html" href="#Ctx">G</a> '


class OutlineLinks(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)
        (self.folder / "symbols").mkdir()
        for name in ("arrow", "ctx"):
            (self.folder / f"symbols/{name}.html").write_text('<p id="here">text</p>')

    def outline(self, href, comment=False):
        link = f'<a class="sym-link" href="{href}">s</a>'
        return Outline(ROW + (f'<span class="ol-comment"># <span class="formula">{link}</span></span>' if comment else link), self.folder)

    def test_accepted(self):
        for href in ("#Ctx", "symbols/arrow.html", "symbols/arrow.html#here"):
            self.outline(href)
        self.outline("symbols/ctx.html", comment=True)

    def test_refused(self):
        for href in ("#Gone", "symbols/gone.html", "symbols/arrow.html#gone", "symbols/ctx.html"):
            with self.subTest(href), self.assertRaises(AssertionError):
                self.outline(href)

    def test_a_comment_ends(self):
        with self.assertRaises(AssertionError):
            Outline(ROW + '<span class="ol-comment"># <span>x</span></span><a class="sym-link" href="symbols/ctx.html">s</a>', self.folder)


if __name__ == "__main__":
    unittest.main()
