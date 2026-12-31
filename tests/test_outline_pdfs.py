#!/usr/bin/env python3
"""tools/outline_pdfs.py: the PDF of an outline has the colours and the text of the page, and its links stay inside the PDF, but for the sources."""
import contextlib
import io
import re
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

try:
    import outline_pdfs
    from pypdf import PdfReader
except ImportError as exc:
    raise unittest.SkipTest(str(exc))

CSS = """
:root { --accent: #112233; }
.outline { color: #e5e5e5; }
.outline .ol-Thm { color: #4ade80; }
.outline .ol-name { color: #ffffff; font-weight: 700; }
.outline a:hover { color: #ff0000; }
.obt .bound { color: #f2d794; }
[data-theory="T"] .outline .sym-link { color: var(--token, #b4e1f3) !important; }
[data-theory="T"] .outline :is([href$="two.html"], [data-symbol-page$="two.html"]) { --token: #86decb; }
"""
PAGE = """<body data-theory="T"><header><a href="../index.html">home</a></header><main><div class="outline"><span class="ol-comment"># Source: <a href="https://example.org/a">https://example.org/a</a></span>
<details class="ol-sec"><summary class="ol-head">First (2)</summary><span id="one"><span class="ol-kind ol-Thm">Thm </span><a class="ol-name" href="theorems/one.html">one</a>
     <a href="#two" data-symbol-page="symbols/two.html" class="sym-link">\u2200</a> x, <a href="#one" class="sym-link">y</a>
     <span class="ol-proof">Proof. <a class="ol-dots" href="proofs/one.html">(...)</a> QED.</span>
</span><span id="two"><span class="ol-kind ol-Thm">Thm </span><a class="ol-name" href="theorems/two.html">two</a>
     <a href="../elsewhere.html">z</a>
     <span class="ol-proof">Proof. <a class="ol-dots" href="proofs/two.html">(...)</a> QED.</span>
</span></details></div></main></body>"""
THEORY = "Thm one (x : A) : B :=\n  (two x) ;\n"


class OutlinePdfs(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.site = Path(folder.name)
        for name, text in (("css/obelisk_pages.css", CSS), ("css/formula_display.css", ""), ("T/T_outline.html", PAGE),
                           ("generated/T.obt", THEORY)):
            (self.site / name).parent.mkdir(exist_ok=True)
            (self.site / name).write_text(text, encoding="utf-8")
        self.rules = outline_pdfs.read_styles(self.site / "css")

    def test_colours(self):
        outline = outline_pdfs.Outline(self.rules, {})
        outline.feed(PAGE)
        shade = {c: s for line in outline.lines for c, s, _, _ in line if c in "\u2200xyz"}
        self.assertEqual(shade, {"\u2200": "#86decb", "x": "#e5e5e5", "y": "#b4e1f3", "z": "#e5e5e5"})

    def test_numbers_at_the_left_edge(self):
        """The number of a row stands in the first column, its text to the right of it, whatever the depth of the section."""
        row = ('<span id="{0}"><span class="ol-num">{1} </span><span class="ol-kind">Thm </span>'
               '<a class="ol-name" href="{0}.html">{0}</a>\n  x = x\n</span>')
        page = ('<main><div class="outline"><details class="ol-sec"><summary class="ol-head">A</summary>' + row.format("one", 7) +
                '<details class="ol-sec"><summary class="ol-head">B</summary>' + row.format("two", 12) + "</details></details></div></main>")
        outline = outline_pdfs.Outline(self.rules, {}, 5)
        outline.feed(page)
        lines = ["".join(c[0] for c in line).rstrip() for line in outline.lines]
        self.assertEqual([line for line in lines if line],
                         ["     A", "7    Thm one", "       x = x", "     B", "12   Thm two", "       x = x"])

    def test_links_stay_inside(self):
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertTrue(outline_pdfs.build(self.site, "T", outline_pdfs.register(), self.rules))
        pdf = PdfReader(self.site / "outlines/T.pdf")
        notes = [a.get_object() for page in pdf.pages for a in page["/Annots"]]
        outside = [a for a in notes if "/A" in a]
        self.assertEqual([a["/A"]["/URI"] for a in outside], ["https://example.org/a"])   # not ../elsewhere.html
        notes = [a for a in notes if "/A" not in a]
        self.assertEqual(len(notes), 3)                        # the third is in the proof
        heights = sorted(float(a["/Dest"][3]) for a in notes)
        self.assertTrue(heights[0] == heights[1] < heights[2])   # two, two and, above it, one
        text = pdf.pages[0].extract_text()
        self.assertEqual(text.count("Proof."), 1)     # two has no proof in the theory file
        self.assertNotIn("(...)", text)
        self.assertEqual([b.title for b in pdf.outline if not isinstance(b, list)], ["First (2)"])

    def test_links_take_little_space(self):
        """1,200 links, more than one compressed stream holds: each has its place, and costs a few bytes, not 200."""
        row = ('<span id="r{0}"><span class="ol-kind">Thm </span><a class="ol-name" href="r{0}.html">r{0}</a>\n  '
               + '<a href="#r0" class="sym-link">f</a> <a href="#r{0}" class="sym-link">g</a> ' * 6 + "\n</span>")
        page = '<main><div class="outline">' + "".join(row.format(n) for n in range(100)) + "</div></main>"
        (self.site / "T/T_outline.html").write_text(page, encoding="utf-8")
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertTrue(outline_pdfs.build(self.site, "T", outline_pdfs.register(), self.rules))
        data = (self.site / "outlines/T.pdf").read_bytes()
        self.assertTrue(data.startswith(b"%PDF-1.5"))
        self.assertNotIn(b"/Subtype /Link", data)
        self.assertNotIn(b"ASCII85", data)
        pdf = PdfReader(io.BytesIO(data), strict=True)
        numbers = [page.indirect_reference.idnum for page in pdf.pages]
        found = [(number, a.get_object()) for number, page in enumerate(pdf.pages) for a in page["/Annots"]]
        self.assertEqual(len(found), 1200)
        for k, (number, link) in enumerate(found):
            place = numbers.index(list.__getitem__(link["/Dest"], 0).idnum)
            if k % 2:                                    # to the row above it
                self.assertEqual(place, number)
                self.assertAlmostEqual(float(link["/Dest"][3]) - float(link["/Rect"][3]), 12, delta=0.2)
            else:                                        # to the first row
                self.assertEqual((place, link["/Dest"][3]), (0, found[0][1]["/Dest"][3]))
        packed = [int(n) for n in re.findall(rb"/Type /ObjStm [^>]*/Length (\d+)", data)]
        self.assertGreater(len(packed), 2)
        self.assertLess(sum(packed), 1200 * 30)


if __name__ == "__main__":
    unittest.main()
