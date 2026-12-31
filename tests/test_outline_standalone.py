"""tools/outline_standalone.py: an outline in parts as one file, whose script unpacks each part as it was."""
import json
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import outline_parts
import outline_standalone


def body(first):
    rows = "".join(f'<span id="r{first}{i}"><i id="term-binding-{first + i}">x</i> <a href="#term-binding-{first + i - 1}" class="s">é</a>'
                   f'<a href="../T/thm.html" class="s">b</a> <a href="outline{"-2" if first < 50 else ""}.html#r500">c</a>\n</span>' for i in range(9))
    return f'<main><div class="outline">{rows}</div></main>'


def page(number, first):
    bar = outline_parts.bar(["One &lt; two", "Three"], number)
    return (f'<html><head><title>T outline, part {number} of 2</title><link rel="stylesheet" href="../css/a.css"><script defer src="../js/a.js"></script>'
            f'{outline_parts.added("<script>finder</script>") if number == 1 else ""}</head><body data-theory="T">{outline_parts.added(bar)}{body(first)}</body></html>')


class OutlineStandalone(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.site = Path(folder.name)
        for name, text in (("css/a.css", "b {}"), ("js/a.js", "run()"), ("T/T_outline.html", page(1, 10)), ("T/T_outline-2.html", page(2, 50))):
            (self.site / name).parent.mkdir(exist_ok=True)
            (self.site / name).write_text(text, encoding="utf-8")
        self.assertTrue(outline_standalone.build(self.site, "T"))
        self.file = (self.site / "outlines/T.html").read_text(encoding="utf-8")

    def test_the_file_has_every_part_once_and_no_other_file(self):
        self.assertEqual(len(re.findall("<script[^>]* data-part>", self.file)), 2)
        self.assertIn("<title>T outline</title>", self.file)
        self.assertNotIn("finder", self.file)
        self.assertNotRegex(self.file, r'<(link|script)[^>]* (href|src)=')
        self.assertIn('<script type="text/plain">\nrun()', self.file)      # it waits for the outline
        self.assertIn("https://obeliskproofassistant.github.io/T/outline.html", self.file)

    @unittest.skipUnless(shutil.which("node"), "node is not installed")
    def test_the_script_unpacks_the_parts(self):
        data = {name: re.findall(rf"<script[^>]* data-{name}>(.*?)</script>", self.file) for name in ("tags", "part")}
        code = (outline_standalone.UNPACK + f"\n(async () => {{ const d = {json.dumps(data)}, tags = (await inflate(d.tags[0])).split('\\n');"
                "console.log(JSON.stringify(await Promise.all(d.part.map(p => unpack(p, tags))))); })();")
        out = json.loads(subprocess.run(["node", "-e", code], capture_output=True, text=True, check=True, timeout=100).stdout)
        site = outline_standalone.SITE_URL
        want = [re.sub(r'"outline(-2)?\.html#', '"#', body(first)).replace("../T/", site + "T/") for first in (10, 50)]
        self.assertEqual([outline_parts.ADDED.sub("", text) for text in out], want)


if __name__ == "__main__":
    unittest.main()
