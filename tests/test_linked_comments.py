"""The links in comments of the MKTD1A outline and entry pages (program/mktd1/site/glossary_page.ML: read_markup, link_names).

An unknown target must be refused, or a comment could point at an explanation that does not exist.
The sentences "in plain words" are complete: every index entry, and every definition of the outline that is none, has one."""
import glob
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

ROWS_SCRIPT = r'''
use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "mktd1/site/glossary_page.ML";
val names = String.tokens Char.isSpace "%s";
val file = "docs/reference/plain_words.txt";
val es = GlossaryPage.parse (GlossaryPage.read_lines ("../" ^ file));
fun message f = (f (); "accepted") handle GlossaryPage.GlossaryError s => s;
fun rows names es = message (fn () => GlossaryPage.complete_rows file names es);
fun without id = List.filter (fn e : GlossaryPage.entry => #id e <> id) es;
fun check (name, got, expected) =
  print ("CHECK " ^ name ^ (if got = expected then " ok\n" else " FAILED: " ^ got ^ "\n"));
val _ = List.app check
  [("complete", rows names es, "accepted"),
   ("missing row", rows names (without "thm_union"), file ^ ": no text for: thm_union"),
   ("missing row of a definition", rows names (without "def_pure_part"), file ^ ": no text for: def_pure_part"),
   ("empty row", rows names ({id = "thm_union", term = "", paras = []} :: without "thm_union"), file ^ ": no text for: thm_union"),
   ("unknown entry", rows (List.filter (fn n => n <> "thm_union") names) es, file ^ ": unknown entry: thm_union")];
val _ = OS.Process.exit OS.Process.success;
'''


def shown_names():
    """The index entries (EntryProofs.check_all: the order files list the registry), then the other definitions of the outline."""
    def names(path):
        with open(path, encoding="utf-8") as f:
            return [line.strip() for line in f if line.strip() and not line.startswith("#")]
    library = os.path.join(REPO, "program", "mktd1")
    entries = [n for path in sorted(glob.glob(os.path.join(library, "library", "order_sec*.txt"))) for n in names(path)]
    return entries + [n for n in names(os.path.join(library, "outline.txt")) if n.startswith("def_") and n not in entries]


class TestLinkedComments(unittest.TestCase):
    def test_links(self):
        self.run_checks(SCRIPT, 12)

    def test_plain_words_are_complete(self):
        self.run_checks(ROWS_SCRIPT % " ".join(shown_names()), 5)

    def run_checks(self, script, count):
        result = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "1500"], input=script, text=True,
                                capture_output=True, cwd=os.path.join(REPO, "program"), timeout=110)
        checks = [line for line in result.stdout.splitlines() if line.startswith("CHECK ")]
        self.assertEqual(result.returncode, 0, result.stdout[-2000:] + result.stderr[-2000:])
        self.assertEqual(len(checks), count)
        self.assertEqual([line for line in checks if not line.endswith(" ok")], [])


if __name__ == "__main__":
    unittest.main()
