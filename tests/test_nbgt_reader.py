"""program/nbgt/theorems.nbgt and its reader: wrong proofs are refused. (That the theorems of theorems.nbgt
are accepted: test_nbgt_pedestal.py.)"""
import unittest

from test_nbgt_pedestal import FILES, poly

WRONG = {     # a proof -> a part of the refusal
    "theorem t : Bot by h;": "no hypothesis, theorem or axiom h",
    "theorem t : forall a. (a = a) proof fix a; show refl(V); qed;": "the reason proves V = V",
    "theorem t : forall a. forall b. (a = b) proof fix a; fix a; show refl(a); qed;": "a is in the statement already",
    "theorem t : forall a. ((a = V) --> (forall b. (b = V))) proof fix a; assume h : a = V; fix a; show h; qed;": "is free in a hypothesis",
    "theorem t : (exists a. (a in V)) proof show witness(V, refl(V)); qed;": "the reason proves V = V",
    "theorem t : forall a. (isEmpty(a) --> Bot) proof fix a; assume h : a = a; show h; qed;": "the premise is isEmpty(a)",
    "theorem t : (a = a) by refl(a);": "free names in the statement of t",
    "theorem t : (V = V) by refl(V); theorem t : (V = V) by refl(V);": "the name t is taken",
    "theorem tarski : (V = V) by refl(V);": "the name tarski is taken",
    "theorem t : forall a. ((exists x. (x in a)) --> isSet(a))\nproof fix a; assume h : (exists x. (x in a));\n"
    "obtain x with k : x in a from h; show witness(a, k); qed;": "line 4: ",
    "theorem t : (V = V) proof have h : V = V by refl(V);": "the proof has no end",
}


class TestNbgtReader(unittest.TestCase):
    def test_refusals(self):
        tries = "".join('val _ = (NBGTReader.theorems_of_text "%s"; print "@@ACCEPTED\\n") handle NBGTLanguage.NBGT m => print ("@@" ^ m ^ "\\n");\n'
                        % ("theory NBGT;\n" + text).replace("\\", "\\\\").replace("\n", "\\n") for text in WRONG)
        code, out = poly(FILES, "val _ = PolyML.print_depth 0;\n" + tries)
        self.assertEqual(code, 0, out[-3000:])
        answers = [line for line in out.splitlines() if line.startswith("@@")]
        self.assertEqual(len(answers), len(WRONG))
        for (text, part), answer in zip(WRONG.items(), answers):
            with self.subTest(text):
                self.assertIn(part, answer)


if __name__ == "__main__":
    unittest.main()
