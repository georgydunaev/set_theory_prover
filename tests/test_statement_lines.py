"""tools/statement_lines.py: a long statement gets lines and stays the same formula."""
import re
import sys
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(REPO)]
from tools import statement_lines  # noqa: E402

LONG = ('⊢ <a href="#all">∀</a><span id="b">a</span>. ((<a href="#p">isProofOf</a>(a, c) ∧ x &lt; y) <a href="#i">⟶</a> (code("(") = {u | u ∈ v} ⟶ '
        'f(⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, ⟨g, h⟩)))')
plain = lambda text: re.sub(r"\s+", "", text)


class StatementLines(unittest.TestCase):
    def test_only_the_spaces_change(self):
        for width in (12, 30, 60):
            made = statement_lines.lines(LONG, width)
            self.assertIn("\n", made)
            self.assertEqual(plain(made), plain(LONG))

    def test_a_short_statement_is_one_line(self):
        self.assertEqual(statement_lines.lines(LONG, 200), LONG)

    def test_a_line_begins_with_its_connective(self):
        made = re.sub(r"<[^>]*>", "", statement_lines.lines(LONG, 60)).split("\n")
        self.assertTrue(all(re.match(r"\s+(⟶|⟨)", line) for line in made[1:]), made)

    def test_a_chain_does_not_move_to_the_right(self):
        made = statement_lines.lines("(aaaa(x) ∧ (bbbb(x) ∧ (cccc(x) ∧ dddd(x))))", 20).split("\n")
        self.assertEqual(len({len(line) - len(line.lstrip()) for line in made[1:]}), 1, made)

    def test_a_bounded_quantifier_stays_together(self):
        made = statement_lines.lines("∀a ∈ trees. (Proves(theory, aaaa(a)) ⟶ Proves(theory, bbbb(a)))", 40)
        self.assertEqual(made.split("\n")[0], "∀a ∈ trees. (Proves(theory, aaaa(a))")

    def test_the_formula_behind_long_quantifiers_gets_its_own_line(self):
        made = statement_lines.lines("∀a ∈ trees. ∀b ∈ trees. (Proves(theory, aaaa(a)) ⟶ Proves(theory, bbbb(a)))", 45)
        self.assertEqual(made.split("\n")[:2], ["∀a ∈ trees. ∀b ∈ trees.", "    (Proves(theory, aaaa(a))"])

    def test_a_short_left_side_is_not_alone(self):
        made = statement_lines.lines("(aaaa(x) ∧ (z ∈ {u | bbbb(u) ∧ cccc(u)}))", 24)
        self.assertIn("∧ (z ∈ {u", made)
        self.assertEqual(plain(made), plain("(aaaa(x) ∧ (z ∈ {u | bbbb(u) ∧ cccc(u)}))"))


if __name__ == "__main__":
    unittest.main()
