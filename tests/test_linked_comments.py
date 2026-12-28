"""The links in comments of the MKTD1A outline and entry pages (program/mktd1/site/glossary_page.ML: read_markup, link_names).

An unknown target must be refused, or a comment could point at an explanation that does not exist."""
import os
import subprocess
import unittest

REPO = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
SCRIPT = r'''
use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "mktd1/site/glossary_page.ML";
val sources = [{kind = "glossary", entries = [("mktd1", {id = "word", term = "A word", paras = []})]},
               {kind = "decisions", entries = [("mktd1", {id = "why", term = "Why?", paras = []})]}];
fun address "def_x" = SOME "proofs/def_x.html" | address _ = NONE;
fun read (link, text) = GlossaryPage.read_markup
  {sources = sources, kind = "glossary", part = "mktd1", link = link, text = text,
   addresses = {part_page = fn (kind, part) => kind ^ "/" ^ part ^ ".html", index_entry = address, site_root = "../"}} "test";
val html = read (GlossaryPage.html_link, GlossaryPage.esc);
val plain = read (#2, fn s => s);
fun refused s = (html s; false) handle GlossaryPage.GlossaryError _ => true;
fun check (name, ok) = print ("CHECK " ^ name ^ (if ok then " ok\n" else " FAILED\n"));
val _ = List.app check
  [("entry", html "see <<def_x>>" = "see <a href=\"proofs/def_x.html\">def_x</a>"),
   ("glossary", html "[[word|w]]" = "<a href=\"glossary/mktd1.html#word\">w</a>"),
   ("decision", html "[[decisions:mktd1/why]]" = "<a href=\"decisions/mktd1.html#why\">Why?</a>"),
   ("file of the site", html "[site:rules/a.pdf|rules]" = "<a href=\"../rules/a.pdf\">rules</a>"),
   ("escaped text", html "a < b" = "a &lt; b"),
   ("plain text", plain "see <<def_x>>, [[word]], a < b" = "see def_x, A word, a < b"),
   ("unknown entry", refused "<<def_y>>"),
   ("unknown word", refused "[[other]]"),
   ("unknown decision", refused "[[decisions:mktd1/word]]"),
   ("unclosed", refused "<<def_x"),
   ("names", GlossaryPage.link_names address "def_x, def_xy, <b title=\"def_x\">def_x</b>" =
             "<a href=\"proofs/def_x.html\">def_x</a>, def_xy, <b title=\"def_x\"><a href=\"proofs/def_x.html\">def_x</a></b>"),
   ("names in a link", GlossaryPage.link_names address "<a href=\"p\"><b>def_x</b></a>" = "<a href=\"p\"><b>def_x</b></a>")];
val _ = OS.Process.exit OS.Process.success;
'''


class TestLinkedComments(unittest.TestCase):
    def test_links(self):
        result = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "1500"], input=SCRIPT, text=True,
                                capture_output=True, cwd=os.path.join(REPO, "program"), timeout=110)
        checks = [line for line in result.stdout.splitlines() if line.startswith("CHECK ")]
        self.assertEqual(result.returncode, 0, result.stdout[-2000:] + result.stderr[-2000:])
        self.assertEqual(len(checks), 12)
        self.assertEqual([line for line in checks if not line.endswith(" ok")], [])


if __name__ == "__main__":
    unittest.main()
