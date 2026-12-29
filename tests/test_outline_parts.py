"""tools/outline_parts.py: a big outline as several pages, and the whole page again from them."""
import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import outline_parts


def row(name, link):
    return (f'<span id="{name}"><span class="ol-num">1 </span><a class="ol-name" href="theorems/{name}.html">{name}</a>\n'
            f'  <a href="#{link}">x</a> <i id="binding-{name}">y</i> <a href="#binding-{name}">y</a>\n</span>')


def section(title, body, closed=False):
    return f'<details class="ol-sec"{"" if closed else " open"}><summary class="ol-head">{title}</summary>{body}</details>'


PAGE = ('<html><head><title>T outline</title></head><body><header>h</header><main><div class="outline" style="--numbers: 5ch"># note\n' +
        section("Small (1)", row("a", "z9")) +
        section("Big (20)   structure Big", section("One (10)", "".join(row(f"b{i}", "a") for i in range(10))) +
                section("Two (10)", "".join(row(f"c{i}", f"b{i}") for i in range(10)))) +
        section("Other (10)", "".join(row(f"z{i}", "a") for i in range(10)), closed=True) +
        '</div></main><div class="sym-tips"></div></body></html>')


class OutlineParts(unittest.TestCase):
    def setUp(self):
        for name, value in (("LIMIT", 2100), ("SMALL", 100)):
            patch = mock.patch.object(outline_parts, name, value)
            patch.start()
            self.addCleanup(patch.stop)
        self.pages = outline_parts.checked_split(PAGE, "T")

    def test_small_outline_has_one_page(self):
        self.assertEqual(outline_parts.split("<body>outline</body>", "T"), ["<body>outline</body>"])
        with mock.patch.object(outline_parts, "LIMIT", 10 ** 6):
            self.assertEqual(outline_parts.split(PAGE, "T"), [PAGE])

    def test_every_part_is_a_page_and_links_find_their_part(self):
        self.assertGreater(len(self.pages), 2)
        ids = [set(re.findall(r'\bid="([^"]+)"', page)) for page in self.pages]
        for number, page in enumerate(self.pages, 1):
            for tag in ("details", "span", "div"):
                self.assertEqual(page.count(f"<{tag}"), page.count(f"</{tag}>"), (number, tag))
            for other, name in re.findall(r'href="(?:outline(?:-(\d+))?\.html)#([^"]+)"', page):
                self.assertIn(name, ids[int(other or 1) - 1])
            for name in re.findall(r'href="#([^"]+)"', page):
                self.assertIn(name, ids[number - 1])
            self.assertEqual('rel="prev"' in page, number > 1)
            self.assertEqual('rel="next"' in page, number < len(self.pages))
            self.assertNotIn('<details class="ol-sec"><summary', page)   # a part does not begin with a closed section alone

    def test_a_section_is_cut_between_its_subsections(self):
        self.assertIn("Big (20)   structure Big (continued)</summary>", "".join(self.pages))
        self.assertNotIn("One (10) (continued)", "".join(self.pages))
        self.assertIn("Big (2 of 2)", self.pages[0])     # the list of parts

    def test_split_again_in_the_site(self):
        with tempfile.TemporaryDirectory() as folder:
            tree = Path(folder) / "T"
            tree.mkdir()
            (tree / "T_outline.html").write_text(PAGE, encoding="utf-8")
            with mock.patch.object(sys, "argv", ["outline_parts.py", folder]), mock.patch("builtins.print"):
                outline_parts.main()
                self.assertEqual(len(outline_parts.files(folder, "T")), len(self.pages))
                self.assertEqual(outline_parts.published(folder, "T"), PAGE)
                with mock.patch.object(outline_parts, "LIMIT", 10 ** 6):
                    outline_parts.main()
            self.assertEqual(sorted(p.name for p in tree.iterdir()), ["T_outline.html", "outline.html"])
            self.assertEqual((tree / "T_outline.html").read_text(encoding="utf-8"), PAGE)


if __name__ == "__main__":
    unittest.main()
