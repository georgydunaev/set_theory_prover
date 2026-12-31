"""The comments of the MKTD1A rules (docs/reference/proof_constructors.tsv, tools/constructor_notation.py).

One sentence on each line, the sorts of all letters first, and a link on every sign of a rule except punctuation and
the letters that the note "Other letters of the rules" explains."""
from html import unescape
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools"))
import constructor_notation as notation  # noqa: E402
import render_proof_constructors  # noqa: E402

RULES = [rule for title, rules in notation.RULE_GROUPS if title != "Axioms" for rule in rules]
LINK = re.compile(r"<a [^>]*>.*?</a>")
# signs that belong to no symbol (operator, 2026-12-09), and the words between the forms of a rule
PUNCTUATION = set("()[],.:;/…") | {"or", "where", "is"}


def unlinked(html):
    return [t for t in re.findall(r"\w+|[^\w\s]", unescape(LINK.sub("", html))) if t not in PUNCTUATION]


class RuleComments(unittest.TestCase):
    def test_every_rule_of_the_pedestal_is_described(self):
        self.assertEqual(set(render_proof_constructors.declarations()), {f"P{stem}_prf" for stem in notation.RULE})

    def test_every_sign_is_a_link(self):
        bad = [(r.stem, unlinked(notation.formula(r.schema, r.stem))) for r in RULES]
        self.assertEqual([], [b for b in bad if b[1]])

    def test_sorts_of_all_letters(self):
        note = notation.href("rule-letters")
        for rule in RULES:
            self.assertTrue(rule.sorts(), rule.stem + ": the first line does not give the sorts")
            html = notation.formula(rule.schema, rule.stem)
            without = set(re.findall(f'href="{note}">([^<]*)</a>', html)) - {"n", "i", "k", "e", "P", "F", "ℬ", "stmt"}
            self.assertEqual(set(), without, rule.stem + ": letters without a sort")

    def test_one_sentence_on_a_line(self):
        lines = [(r.stem, line) for r in notation.RULE.values() for line in r.comment + r.examples]
        lines += [("notes", line) for line in notation.RULE_NOTES]
        for stem, line in lines:
            prose = re.sub(r"`[^`]*`", "x", line)
            self.assertIsNone(re.search(r"\. +\S", prose), f"{stem}: {line}")
            self.assertEqual(0, line.count("`") % 2, f"{stem}: {line}")

    def test_outline_lines(self):
        lines = list(notation.outline())
        keys = [key for key, _ in lines]
        self.assertEqual(keys.count("rule"), len(RULES))
        self.assertEqual([i for i, k in enumerate(keys) if k == "html"], [i - 1 for i, k in enumerate(keys) if k == "text"])
        for key, text in lines:
            self.assertNotRegex(text, r"[\t\n`]")
            if key == "text":
                self.assertNotIn("<a ", text)

    def test_a_word_is_linked_once(self):
        linked = set()
        html = notation.inline("A proof and a proof of ForaL.", "ExisL", linked=linked)
        self.assertEqual(html, 'A <a href="../symbols/prf-sort.html">proof</a> and a proof of <a href="rule_PForaL_prf.html">ForaL</a>.')
        self.assertEqual(notation.inline("A proof.", "ExisL", linked=linked), "A proof.")


if __name__ == "__main__":
    unittest.main()
