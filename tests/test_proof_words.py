"""Every word, sign and variable of a displayed proof leads somewhere (Morty, 2026-12-31): tools/obt_places.py, view_obt.py, proof_words.py."""
import os
import re
import sys
import unittest

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_DIR)
from tools import obt_places, proof_words, view_obt  # noqa: E402

WORDS = "../../words/obt/"
# [WHY] A sample, 4 seconds; all texts take a minute. The files are those with calc, algebra, where, Notation and Example.
FILES = ["texts/common/abelian_group.obt", "texts/common/ring_abbreviations.obt", "texts/common/equality.obt", "texts/analysis/cosine_laws.obt",
         "program/obt/hott.obt", "program/obt/metamath.obt", "program/obt/zfct.obt"]


class Links(unittest.TestCase):
    def test_every_word_leads_somewhere(self):
        entries = {entry for language, entry in proof_words.entries() if language == "obt"}
        for name in FILES:
            path = os.path.join(REPO_DIR, name)
            with open(path, encoding="utf-8") as f:
                text = f.read()
            links, missing = view_obt.links_of(path, text, True, WORDS), []
            tokens = view_obt.read_tokens(text)
            binding = obt_places.Places(tokens, view_obt.is_premise).binding     # a place that binds a name is where its uses lead
            for number, (kind, word, role) in enumerate(tokens):
                if number in links.places:
                    address = links.places[number]
                    if address.startswith(WORDS):
                        self.assertIn(address[len(WORDS):-5], entries, f"{name}: {word}")
                elif kind in ("word", "num") and role not in ("name", "comment") and number not in binding:
                    missing.append(word)
            with self.subTest(file=name):
                self.assertEqual(missing, [])

    def test_scopes(self):
        """A variable leads to the nearest binder around it."""
        text = "Thm t (A : type) (x : A) : (y : A) -> A :=\n  fun (x : A) => x ;\n"
        links = view_obt.linked(text, {})
        tokens = view_obt.read_tokens(text)
        inner = [i for i, (_, word, _) in enumerate(tokens) if word == "x"]
        self.assertEqual(len(inner), 3)
        self.assertEqual(links.places[inner[2]], f"#b-{inner[1]}")


class Pages(unittest.TestCase):
    def test_pages(self):
        """Each language has its pages, and a link of a page to another word finds it."""
        found = proof_words.pages()
        for language, entry in proof_words.entries():
            self.assertIn(f"words/{language}/{entry}.html", found)
        for page, text in found.items():
            for href in re.findall(r'href="([^"#:]+)', text):
                target = os.path.normpath(os.path.join(os.path.dirname(page), href))
                if target.startswith("words/"):
                    self.assertIn(target, found, page)

    def test_words_of_mktds(self):
        """program/mktds/site/mktds_source_page.ML links only pages that exist."""
        with open(os.path.join(REPO_DIR, "program/mktds/site/mktds_source_page.ML"), encoding="utf-8") as f:
            source = f.read()
        marks = re.search(r"val marks = \[(.*?)\]\n", source, re.S)[1]
        used = set(re.findall(r'", "([a-z]+)"\)', marks)) | set(re.findall(r'page "([a-z-]+)"', source))
        used |= set(re.findall(r'\("([a-z]+)", "(?:def_)?"\)', source)) | {"proof", "qed", "if", "discouraged"}
        for words in re.findall(r"val (?:naming|block)_words = \[(.*?)\]", source):
            used |= set(re.findall(r'"([a-z]+)"', words))
        self.assertLessEqual(used, {entry for language, entry in proof_words.entries() if language == "mktds"})
        self.assertGreater(len(used), 30)


if __name__ == "__main__":
    unittest.main()
