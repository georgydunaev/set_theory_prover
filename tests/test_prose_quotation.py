#!/usr/bin/env python3
"""Sentences about syntax: rules 1 to 4 and 9 of docs/want/PRESENTATION_RULES.md, "Sentences about syntax".

Reported in the hand-written texts below:
  - quotation signs and brackets that do not match;
  - a formula inside English quotation marks (a logical sign or a formula letter);
  - "implies" in a row about one formula or rule (plain_words.txt, proof_constructors.tsv);
  - a formula letter that stands directly beside a connective without antiquotation, as in ¬𝛗;
  - a sentence in the place of a formal rule (the column Schema of proof_constructors.tsv).
The test cannot decide whether a sentence is true or names the right kind.

  python3 tests/test_prose_quotation.py
"""
import os
import re
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REF = 'docs/reference/'
ROWS = [REF + 'plain_words.txt', REF + 'proof_constructors.tsv']
TEXTS = ROWS + [REF + 'glossary.txt', REF + 'extensions.txt', REF + 'outline_intros.txt', 'docs/decided/decisions.txt']

SIGNS = '¬∧∨⟶⟷→↔∀∃⊢⊥⊤∈'
LETTERS = '𝛂𝛃𝛄𝛗𝛙𝛘αβγφψχ'
QUOTED = re.compile(r'"([^"\n]*)"|“([^”\n]*)”')
FORMULA = re.compile('[%s%s]' % (SIGNS, LETTERS))
# Only the bold letters: a plain φ also stands for a class term in some systems. A letter before ) is not reported,
# because it may fill a place of a statement, as in (𝒯, [] ⊢ 𝛗) ⟶ ⟦𝛗⟧.
BARE = re.compile('[¬∧∨⟶⟷][ (]*[𝛂𝛃𝛄𝛗𝛙𝛘]|[𝛂𝛃𝛄𝛗𝛙𝛘] *[∧∨⟶⟷]')
# The words that a formal rule may contain: joining words, the operation "minus" on lists, and names of the syntax.
RULE_WORDS = {'and', 'or', 'where', 'is', 'minus', 'let', 'in', 'stmt'}
PAIRS = {'›': '‹', '⟧': '⟦', '⦄': '⦃'}


def problems(text, row):
    """The problems of one line of prose."""
    found, stack = [], []
    for c in text:
        if c in PAIRS.values():
            stack.append(c)
        elif c in PAIRS and (not stack or stack.pop() != PAIRS[c]):
            found.append('unmatched ' + c)
            break
    if stack:
        found.append('unmatched ' + stack[-1])
    for m in QUOTED.finditer(text):
        inside = m[1] if m[1] is not None else m[2]
        if FORMULA.search(inside):
            found.append('formula in English quotation marks: ' + m[0])
    if row and re.search(r'\bimpl(y|ies)\b', text, re.I):
        found.append('"implies"')
    for m in BARE.finditer(text):
        found.append('formula letter without antiquotation: ' + m[0])
    return found


def prose_in_rule(schema):
    """The words of a rule that are neither formal text nor joining words."""
    return [w for w in re.findall(r'(?<![\w⦃])[a-z]{2,}(?!\w)', schema) if w not in RULE_WORDS]


class ProseQuotation(unittest.TestCase):
    def test_rules_are_formal(self):
        bad = []
        with open(os.path.join(ROOT, REF + 'proof_constructors.tsv'), encoding='utf-8') as f:
            for n, line in enumerate(f, 1):
                if line.strip() and not line.startswith('#'):
                    stem, _, schema = line.split('\t')[:3]
                    words = prose_in_rule(schema)
                    if words:
                        bad.append('%d: %s: prose in a formal rule: %s' % (n, stem, ' '.join(words)))
        self.assertEqual([], bad, '\n' + '\n'.join(bad))

    def test_finds_prose_in_a_rule(self):
        for schema in ('stmt(E, PedestalDef(n, v)) = the statement that the definition with the name n has for the variables v',
                       'Look up the defining statement by name and instantiate its parameters.',
                       'Stands for premise i of the nearest enclosing alias.'):
            self.assertTrue(prose_in_rule(schema), schema)

    def test_texts(self):
        bad = []
        for path in TEXTS:
            with open(os.path.join(ROOT, path), encoding='utf-8') as f:
                for n, line in enumerate(f, 1):
                    if not line.startswith('#'):
                        bad += ['%s:%d: %s' % (path, n, p) for p in problems(line, path in ROWS)]
        self.assertEqual([], bad, '\n' + '\n'.join(bad))

    def test_finds_each_problem(self):
        for text in ('‹¬⟦𝛗⟧', '"β implies γ"', 'α implies β', 'the formula ¬𝛗', '‹𝛗 ∧ ⟦𝛙⟧›', '⟦𝛗›'):
            self.assertTrue(problems(text, True), text)

    def test_accepts_the_rules(self):
        for text in ('If ⟦𝛗⟧, then (if ⟦𝛙⟧, then ⟦𝛗⟧).', 'The formula ‹¬⟦𝛗⟧› is derivable.', 'The row "Theory".',
                     '𝛗[t/x] has been derived.'):
            self.assertEqual([], problems(text, True), text)


if __name__ == '__main__':
    unittest.main()
