"""The reader of program/base/theories/*.base: wrong proofs are refused. (That the files are accepted: test_base_pedestal.py.)"""
import unittest

from test_base_pedestal import READER, poly

QUIET = "val _ = PolyML.print_depth 0;\n"
WRONG = {     # a text -> a part of the refusal
    "theorem t : Bot by h;": "no hypothesis, theorem or axiom h",
    "axiom extensionality : forall a b. a = b;": "another statement: extensionality",
    "axiom new : Bot;": "no axiom new",
    "axiom set_exists : exists x. isSet(x);\naxiom set_exists : exists x. isSet(x);": "line 3: the name set_exists is taken",
    "theorem t : forall a. a = a proof fix a; show refl(V); qed;": "the reason proves V = V",
    "theorem t : forall a b. a = b proof fix a a; show refl(a); qed;": "a is in the statement already",
    "theorem t : forall a. a = V --> forall b. b = V proof fix a; assume h : a = V; fix a; show h; qed;": "is free in a hypothesis",
    "theorem t : forall a. a = a --> Bot proof fix a; assume h : a = V; show h; qed;": "the premise is a = a",
    "theorem t : a = a by refl(a);": "free names in the statement of t",
    "theorem t : V = V proof let f := 0; show refl(f); qed;": "the reason proves",
    "theorem t : forall f. f = f proof fix f; let f := 0; show refl(f); qed;": "f is used already",
    "theorem t : forall x. x in V by search;": "t:",
    "theorem t : forall x. x in V by tableau();": "by: no proof found",
    "define union(a) := a;": "union: the name is already used",
    "define F(a) := a;": "F: the name is already used",
    "theorem t : G(V) by search;": "no definition of G",
    "theorem t : F(V) --> F(0) proof assume h : F(V); show h; qed;": "the reason proves F(V)",
    "theorem t : V = V by refl(V)": "expected ; instead of the end",
}


class TestBaseReader(unittest.TestCase):
    def test_refusals(self):
        # each text in a process of its own would be slow; the names that one text declares are not used by the next
        tries = "".join('val _ = (BaseReader.read_text "" "%s"; print "@@ACCEPTED\\n") handle BaseLanguage.BASE m => print ("@@" ^ m ^ "\\n");\n'
                        % ("theory BASE;\n" + text).replace("\\", "\\\\").replace("\n", "\\n") for text in WRONG)
        code, out = poly(READER, QUIET + tries)
        self.assertEqual(code, 0, out[-3000:])
        answers = [line for line in out.splitlines() if line.startswith("@@")]
        self.assertEqual(len(answers), len(WRONG))
        for (text, part), answer in zip(WRONG.items(), answers):
            with self.subTest(text):
                self.assertIn(part, answer)


if __name__ == "__main__":
    unittest.main()
