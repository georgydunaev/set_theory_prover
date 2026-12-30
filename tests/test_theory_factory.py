#!/usr/bin/env python3
"""tools/theory_factory.py: a type theory from a presentation of a category (docs/explain/THEORY_FACTORY.md)."""
import concurrent.futures
import contextlib
import io
import itertools
import os
import subprocess
import sys
import tempfile
import unittest

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "tools"))
import theory_factory as factory  # noqa: E402

FOLDER = os.path.join(REPO, "program", "obt", "categories")
EXAMPLES = ("arrow", "graph", "involution", "simplexes2")
PROVED = ("numbers", "simplexes")  # tests/test_proved_category.py

# presentations that need more than the examples do
OTHERS = {
    # two terminal objects; the names are those that the factory uses for variables
    "two_ends": """category TwoEnds
objects A P x
arrow h : A -> P
arrow p : P -> A
arrow y : x -> A
equation h p = id
equation p h = id
""",
    # k goes through the terminal object T, but its point is made by k only: the factory gives that point a name
    "named": """category Named
objects T a c
arrow e : a -> T
arrow q : T -> a
arrow k : a -> c
arrow z : c -> T
equation e q = id
equation k = k q e
equation z k = e
""",
    # p and q are different, but p e = q e: with a constructor for T, (p T_point) = (q T_point) would be lost
    "not_epi": """category NotEpi
objects T a c
arrow e : a -> T
arrow p : T -> c
arrow q : T -> c
equation p e = q e
""",
    "integers": """category Integers
objects Z
arrow up : Z -> Z
arrow down : Z -> Z
equation up down = id
equation down up = id
""",
    "loop": "category Loop\nobjects L\narrow g : L -> L\n",
}

HEAD = "category C\nobjects A B\narrow f' : A -> B\narrow g : B -> A\n"
REFUSED = {
    "category C\n": "a category without objects",
    "objects A\n": "the line category NAME is missing",
    HEAD + "equation g f' = f' g\n": "line 5: the sides have different ends: A -> A and B -> B",
    HEAD + "equation f' = id\n": "line 5: the sides have different ends: A -> B and A -> A",
    HEAD + "equation f' f' = f'\n": "line 5: f' f' does not compose: f' ends in B, f' begins in A",
    HEAD + "equation k = f'\n": "line 5: unknown arrow k",
    HEAD + "equation id = id\n": "line 5: id = id does not say at which object",
    HEAD + "equation g id = g\n": "line 5: id stands alone",
    HEAD + "equation g f'\n": "line 5: expected PATH = PATH",
    HEAD + "arrow k : A -> D\n": "line 5: unknown object D",
    HEAD + "arrow g : A -> B\n": "line 5: the name g is declared twice",
    HEAD + "objects A\n": "line 5: the name A is declared twice",
    HEAD + "arrow plus : A -> B\n": "line 5: plus is a name of the library",
    HEAD + "arrow End : A -> B\n": "line 5: End has a fixed meaning",
    HEAD + "arrow A_point : A -> B\n": "the factory needs the name A_point for itself",
    HEAD + "arrow 2k : A -> B\n": "line 5: '2k' is no name",
    HEAD + "arrows k : A -> B\n": "line 5: expected category NAME",
    HEAD + "equation g f' = id\ntheorem wrong : f' g = id\n": "the theorem wrong does not follow from the equations: f' g is f' g, id is id",
    # the braid relation: its rules in this order of paths have no end
    "category Braids\nobjects B\narrow a : B -> B\narrow b : B -> B\nequation a b a = b a b\n": "do not become confluent rules within the limit",
    "category Many\nobjects A B\n" + "".join(f"arrow k{i} : A -> B\n" for i in range(300)): "has 302 arrows",
}


def read(name):
    with open(os.path.join(FOLDER, name), encoding="ascii") as f:
        return f.read()


def parts(text):
    category = factory.read_category(text)
    paths = factory.Paths(category, factory.complete(category))
    return category, paths, factory.TermRules(category, paths)


def compiled(path):
    done = subprocess.run([os.path.join(REPO, "obelisk"), "compile", path], capture_output=True, text=True, timeout=110, check=False)
    return done.returncode, done.stdout + done.stderr


class TestFactory(unittest.TestCase):
    def test_the_files_are_those_of_the_tool(self):
        self.assertEqual(sorted(os.listdir(FOLDER)), sorted([n + end for n in EXAMPLES for end in (".cat", ".obt")]
                                                              + [n + end for n in PROVED for end in (".obt", "_theory.obt")]))
        self.assertEqual(read("simplexes2.cat"), factory.simplexes(2))
        for name in EXAMPLES:
            self.assertEqual(read(name + ".obt"), factory.generate(read(name + ".cat"), name + ".cat", FOLDER),
                             f"write it again: python3 tools/theory_factory.py program/obt/categories/{name}.cat --check")

    def test_the_type_checker_accepts_every_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            files = [os.path.join(FOLDER, name + ".obt") for name in EXAMPLES]
            files += [os.path.join(REPO, "examples", "obt", name + ".obt") for name in ("triangle", "symmetry")]
            for name, text in OTHERS.items():
                files.append(os.path.join(tmp, name + ".obt"))
                with open(files[-1], "w", encoding="ascii") as f:
                    f.write(factory.generate(text, name + ".cat", tmp))
            # Empty and the programs of the library can be used together with a theory of the factory
            files.append(os.path.join(tmp, "with_empty.obt"))
            with open(files[-1], "w", encoding="ascii") as f:
                f.write(f'use "{FOLDER}/simplexes2.obt";\nuse "{factory.STD}/abstract.obt";\n'
                        "Schema any (v : Empty) : D2 := (absurd (x. D2) v) ;\n")
            with concurrent.futures.ThreadPoolExecutor(3) as pool:
                for path, (code, out) in zip(files, pool.map(compiled, files)):
                    with self.subTest(os.path.basename(path)):
                        self.assertEqual(code, 0, out)
                        self.assertNotIn("warning", out)
                        self.assertNotIn("axioms:", out)

    def test_the_type_checker_refuses_a_wrong_equation(self):
        """The theorems equation_N are proofs from the rules: with a wrong rule they fail."""
        text = read("involution.obt").replace("(g (g x)) =COMP= x : G", "(g (g x)) =COMP= (g x) : G").replace("../std", factory.STD)
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "wrong.obt")
            with open(path, "w", encoding="ascii") as f:
                f.write(text)
            code, out = compiled(path)
        self.assertEqual(code, 1)
        self.assertIn("rejected  equation_1", out)

    def test_a_program_computes_the_corners(self):
        done = subprocess.run([os.path.join(REPO, "obelisk"), "extract", os.path.join(REPO, "examples", "obt", "triangle.obt"), "corners"],
                              capture_output=True, text=True, timeout=110, check=False)
        self.assertEqual(done.returncode, 0, done.stderr)
        zero, one, two = ("(d2_1 (d1_1 D0_point))", "(d2_0 (d1_1 D0_point))", "(d2_0 (d1_0 D0_point))")
        expected = "(nil D2)"
        for corner in (two, zero, two, one, one, zero):
            expected = f"(cons D2 {corner} {expected})"
        self.assertEqual(done.stdout.strip(), "corners = " + expected)

    def test_the_simplexes_are_the_monotone_maps(self):
        """The arrows Dm -> Dn are the monotone maps from {0..m} to {0..n}: every one, and each once."""
        for top in (0, 1, 2, 3):
            _, paths, _ = parts(factory.simplexes(top))

            def as_map(path, m):
                values = list(range(m + 1))
                for g in reversed(path):
                    k = int(g.split("_")[1])
                    values = [v + (v >= k) if g[0] == "d" else v - (v > k) for v in values]
                return tuple(values)
            for m, n in itertools.product(range(top + 1), repeat=2):
                self.assertEqual(sorted(as_map(p, m) for p in paths.homs[f"D{m}", f"D{n}"]),
                                 list(itertools.combinations_with_replacement(range(n + 1), m + 1)))

    def test_what_is_known(self):
        found = {}
        for name, text in [(n, read(n + ".cat")) for n in EXAMPLES] + list(OTHERS.items()):
            _, paths, terms = parts(text)
            found[name] = (paths.finite, paths.excluded_middle()[0], list(terms.points), list(terms.named))
        self.assertEqual(found, {
            "arrow": (True, False, ["one"], []), "graph": (True, False, ["V"], []), "involution": (True, True, [], []),
            "simplexes2": (True, False, ["D0"], []), "two_ends": (True, False, ["A", "P"], []),
            "named": (True, False, ["T"], ["c_point_1"]), "not_epi": (True, False, [], []),
            "integers": (False, True, [], []), "loop": (False, False, [], [])})
        # no inverse of up is among the paths that are tried: then nothing is claimed
        _, paths, _ = parts("category Far\nobjects Z\narrow up : Z -> Z\narrow down : Z -> Z\narrow other : Z -> Z\n"
                            "equation up down down down = id\nequation down down down up = id\n")
        self.assertEqual((paths.finite, paths.excluded_middle()[0]), (False, None))

    def test_the_comment_of_an_infinite_category_claims_no_model(self):
        text = factory.generate(OTHERS["integers"])
        self.assertIn("not checked: the rules in the presheaf model", text)
        self.assertNotIn("natural map", text)

    def test_refused(self):
        for text, message in REFUSED.items():
            with self.subTest(message), tempfile.TemporaryDirectory() as tmp:
                path = os.path.join(tmp, "input.cat")
                with open(path, "w", encoding="ascii") as f:
                    f.write(text)
                err = io.StringIO()
                with contextlib.redirect_stderr(err), contextlib.redirect_stdout(io.StringIO()):
                    code = factory.main([path])
                self.assertEqual(code, 1)
                self.assertIn("refused: ", err.getvalue())
                self.assertIn(message, err.getvalue())
                self.assertEqual(os.listdir(tmp), ["input.cat"])

    def test_the_model_finds_a_wrong_text(self):
        """Each change of the generated text is false in the model."""
        changes = {
            "graph": [("(r x) =COMP= V_point : V", "(r x) =COMP= (r (s V_point)) : E", "a side is no element of E"),
                      ("  Computation\n    (x : E)", "  Computation\n    (x : V) |- (s x) =COMP= (t x) : E ;\n    (x : E)", "does not hold at the object V"),
                      ("and t (x : V) |- (t x) : E", "and t (x : E) |- (t x) : E", "the functions are not the arrows"),
                      ("(Id E (s (r (s (r x)))) (s (r x)))", "(Id E (s (r (s (r x)))) x)", "loop_twice does not hold"),
                      (factory.proved_category.object_block("E"), factory.terminal_block("E", dict(zip("xyphPA", "xyphPA"))), "E gets a point")],
            "involution": [("(g (g x)) =COMP= x", "(g (g x)) =COMP= (g x)", "does not hold at the object G")],
            "simplexes2": [("(s1_1 (d2_0 x)) =COMP= (d1_0 D0_point)", "(s1_1 (d2_0 x)) =COMP= (d1_1 D0_point)", "does not hold at the object D0"),
                           ("(s1_0 (d2_1 x)) =COMP= x", "(s1_0 (d2_2 x)) =COMP= x", "does not hold at the object D0 for the arrow d1_0"),
                           ("|- (D0_rec P p x) : (P x)", "|- (D0_rec P p x) : (P D0_point)", "are not those of a type with one element")]}
        for name, wrong in changes.items():
            category, paths, terms = parts(read(name + ".cat"))
            text = read(name + ".obt")
            factory.check_model(category, text, terms.named, paths.homs)
            for old, new, message in wrong:
                with self.subTest(new):
                    self.assertIn(old, text)
                    with self.assertRaisesRegex(factory.ModelError, message):
                        factory.check_model(category, text.replace(old, new, 1), terms.named, paths.homs)

    def test_the_model_finds_a_wrong_completion(self):
        """With one more rule on paths the factory makes a consistent text about another category; the model refuses it."""
        category = factory.read_category(OTHERS["not_epi"])
        paths = factory.Paths(category, {("q",): ("p",)})
        terms = factory.TermRules(category, paths)
        text = factory.write_theory(category, paths, terms, None, "x.cat", REPO)
        with self.assertRaises(factory.ModelError):
            factory.check_model(category, text, terms.named, paths.homs)
        with self.assertRaises(factory.ModelError):
            factory.check_model(category, text, terms.named)  # by the rules in the text alone

    def test_the_rules_must_be_confluent(self):
        """With the other corner in one rule, (s1_0 (d2_2 (d1_0 D0_point))) computes to two different corners."""
        _, _, terms = parts(read("simplexes2.cat"))
        point = ("const", "D0_point")
        rule = ((("s1_0", "d2_2"), ("var", "D1")), (("d1_1",), point))
        terms.check()
        terms.rules[terms.rules.index(rule)] = (rule[0], (("d1_0",), point))
        with self.assertRaisesRegex(factory.FactoryError, "not confluent"):
            terms.check()

    def test_check_writes_only_an_accepted_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "loop.cat")
            with open(path, "w", encoding="ascii") as f:
                f.write(OTHERS["loop"])
            with contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(factory.main([path, "-o", os.path.join(tmp, "out.obt"), "--check"]), 0)
            self.assertIn("[PASS]", out.getvalue())
            self.assertEqual(sorted(os.listdir(tmp)), ["loop.cat", "out.obt"])
            with contextlib.redirect_stdout(io.StringIO()), self.assertRaises(factory.FactoryError):
                factory.save(os.path.join(tmp, "bad.obt"), "Thm a : B := c ;\n", True)
            self.assertEqual(sorted(os.listdir(tmp)), ["loop.cat", "out.obt"])

    def test_a_constructor_of_another_type_is_seen(self):
        """GitHub #351: with any line breaks, because the type checker does not look at them."""
        rule = "Type Trick\nFormation\n  |- Trick : type ;\nIntroduction\n  |- trick : Empty ;\nEnd ;\n"
        for text in (rule, rule.replace("\n", " "), "Thm a : A := b ;" + rule.replace("\n", " "), rule.replace("\n", "\n\n") + "# End ;"):
            with self.subTest(text=text):
                self.assertEqual(list(factory.proved_category.foreign_constructors(text)), [("Trick", "Empty")])
        self.assertEqual(list(factory.proved_category.foreign_constructors(rule.replace(": Empty", ": Trick").replace("\n", " "))), [])


if __name__ == "__main__":
    unittest.main()
