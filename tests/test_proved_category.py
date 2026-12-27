#!/usr/bin/env python3
"""tools/proved_category.py: categories given with proofs of their laws, and the theories written from them."""

import concurrent.futures
import contextlib
import io
import itertools
import os
import random
import subprocess
import sys
import tempfile
import unittest

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "tools"))
import proved_category  # noqa: E402
import theory_factory as factory  # noqa: E402

FOLDER = os.path.join(REPO, "program", "obt", "categories")
PROVED = ("numbers", "simplexes")

# one object, whose arrows are the numbers with addition
MONOID = f'''use "{factory.STD}/functions.obt";
use "{factory.STD}/nat.obt";
use "{factory.STD}/unit.obt";
abbrevType Ob := Unit ;
abbrevType Hom (a : Unit) (b : Unit) := Nat ;
abbrevTerm ident (a : Ob) : (Hom a a) := 0 ;
abbrevTerm comp (a : Ob) (b : Ob) (c : Ob) (g : (Hom b c)) (f : (Hom a b)) : (Hom a c) := (plus g f) ;
Schema left_id (a : Ob) (b : Ob) (f : (Hom a b)) : (Id (Hom a b) (comp a b b (ident b) f) f) := (refl f) ;
Schema right_id (a : Ob) (b : Ob) (f : (Hom a b)) : (Id (Hom a b) (comp a a b f (ident a)) f) := (plus_zero f) ;
Schema assoc (a : Ob) (b : Ob) (c : Ob) (d : Ob) (h : (Hom c d)) (g : (Hom b c)) (f : (Hom a b))
  : (Id (Hom a d) (comp a b d (comp b c d h g) f) (comp a c d h (comp a b c g f))) := (plus_assoc h g f) ;
'''
RIGHT = MONOID[MONOID.index("Schema right_id"):MONOID.index("Schema assoc")]
# name: (the text, a part of the refusal)
REFUSED = {
    "a_law_is_missing": (MONOID.replace(RIGHT, ""), "no definition of right_id"),
    "a_law_is_an_axiom": (MONOID.replace(RIGHT, RIGHT.replace("Schema", "Axm").replace(" := (plus_zero f)", "")), "has axioms"),
    "a_law_is_a_constant_without_a_rule": (
        MONOID.replace(RIGHT, "Const right_id (a : Ob) (b : Ob) (f : (Hom a b)) |- (right_id a b f) : (Id Nat (plus f 0) f) ; End ;\n"),
        "right_id is not known to end"),
    "a_law_is_proved_by_itself": (
        MONOID.replace(RIGHT, "Const right_id (a : Ob) (b : Ob) (f : (Hom a b)) |- (right_id a b f) : (Id Nat (plus f 0) f) ;\n  Computation\n"
                              "    (a : Ob) (b : Ob) (f : (Hom a b)) |- (right_id a b f) =COMP= (right_id a b f) : (Id Nat (plus f 0) f) ;\nEnd ;\n"),
        "right_id is not known to end"),
    "a_law_is_a_constructor": (
        MONOID.replace(RIGHT, "Type Trick\n  Formation Trick : type ;\n  Introduction (a : Ob) (b : Ob) (f : (Hom a b)) |- (right_id a b f) : (Id Nat (plus f 0) f) ;\nEnd ;\n"),
        "Trick gives an element of Id"),
    "an_element_of_an_earlier_type": (
        "".join(MONOID.partition("abbrevType Ob")[:1]) + "Type Trick\n  Formation Trick : type ;\n  Introduction trick : Empty ;\nEnd ;\n"
        + "".join(MONOID.partition("abbrevType Ob")[1:]), "Trick gives an element of Empty"),
    "a_proof_is_wrong": (MONOID.replace("(plus_zero f)", "(refl f)"), "the type checker rejects"),
    "another_statement_under_the_name": (MONOID.replace(RIGHT, "Schema right_id (a : Ob) (b : Ob) (f : (Hom a b)) : (Id Nat f f) := (refl f) ;\n"),
                                         "holds_"),
    "half_a_terminal_object": (MONOID + "abbrevTerm terminal : Ob := star ;\n", "missing: to_terminal, terminal_unique"),
    "a_name_is_taken": (MONOID + "abbrevTerm act : Nat := 0 ;\n", "the names act are taken"),
}


def run(source, output):
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = factory.main([source, "-o", output])
    return code, out.getvalue() + err.getvalue()


def obelisk(*arguments):
    done = subprocess.run([os.path.join(REPO, "obelisk"), *arguments], capture_output=True, text=True, timeout=110, check=False)
    return done.returncode, done.stdout + done.stderr


def written(word):
    return "".join({"s": "(skip ", "h": "(hit "}[c] for c in word) + "done" + ")" * len(word)


def maps(a, b):
    """The monotone maps from a to b elements with their words, as skip and hit are explained in simplexes.obt."""
    for values in itertools.combinations_with_replacement(range(b), a):
        word, at = "", 0
        for v in values:
            word += "s" * (v - at) + "h"
            at = v
        yield values, word + "s" * (b - at)


class TestProvedCategory(unittest.TestCase):
    def test_the_files_are_those_of_the_tool(self):
        for name in PROVED:
            with open(os.path.join(FOLDER, name + "_theory.obt"), encoding="ascii") as f:
                self.assertEqual(proved_category.write(os.path.join(FOLDER, name + ".obt"), FOLDER), f.read(),
                                 f"write it again: python3 tools/theory_factory.py program/obt/categories/{name}.obt")

    def test_another_category(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = os.path.join(tmp, "monoid.obt")
            with open(source, "w", encoding="ascii") as f:
                f.write(MONOID)
            code, out = run(source, os.path.join(tmp, "out.obt"))
            self.assertEqual(code, 0, out)

    def test_refused(self):
        def attempt(item):
            name, (text, _) = item
            source = os.path.join(tmp, name + ".obt")
            with open(source, "w", encoding="ascii") as f:
                f.write(text)
            done = subprocess.run([sys.executable, os.path.join(REPO, "tools", "theory_factory.py"), source, "-o", os.path.join(tmp, name + "_out.obt")],
                                  capture_output=True, text=True, timeout=110, check=False)
            return done.returncode, done.stdout + done.stderr
        with tempfile.TemporaryDirectory() as tmp, concurrent.futures.ThreadPoolExecutor(3) as pool:
            for (name, (_, words)), (code, out) in zip(REFUSED.items(), pool.map(attempt, REFUSED.items())):
                with self.subTest(name):
                    self.assertEqual(code, 1, out)
                    self.assertIn(words, out)
                    self.assertFalse(os.path.exists(os.path.join(tmp, name + "_out.obt")))

    def test_the_simplexes_compose_as_functions(self):
        """The words of simplexes.obt are the monotone maps, and `then` is the composition of functions."""
        rng, cases = random.Random(3), []
        for _ in range(60):
            a, b, c = rng.randrange(5), rng.randrange(1, 5), rng.randrange(1, 5)
            (f, word_f), (g, word_g) = rng.choice(list(maps(a, b))), rng.choice(list(maps(b, c)))
            both = tuple(g[v] for v in f)
            cases.append((a, c, word_f, word_g, dict(maps(a, c))[both]))
        theorems = "".join(f"Thm composite_{i} : (Id (Mono {a} {c}) (then {written(f)} {written(g)}) {written(h)}) := (refl {written(h)}) ;\n"
                           for i, (a, c, f, g, h) in enumerate(cases))
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "composites.obt")
            with open(path, "w", encoding="ascii") as f:
                f.write(f'use "{FOLDER}/simplexes.obt";\n' + theorems)
            code, out = obelisk("compile", path)
        self.assertEqual(code, 0, out[-2000:])

    def test_the_theorems_over_all_simplexes(self):
        code, out = obelisk("compile", os.path.join(REPO, "program", "obt", "simplextt.obt"))
        self.assertEqual(code, 0, out)
        self.assertNotIn("axioms:", out)


if __name__ == "__main__":
    unittest.main()
