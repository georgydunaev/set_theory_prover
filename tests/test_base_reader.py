"""program/base/theories/*.base and their reader: the theorems are those of the SML files, and wrong proofs are refused."""
import unittest

from test_base_pedestal import END, FILES, LIBRARY, poly

READER = FILES + ["base/base_trees.ML", "base/base_prover.ML", "base/base_pairs.ML", "base/class_prover.ML", "base/base_library.ML",
                  "base/base_reader.ML"]
QUIET = "val _ = PolyML.print_depth 0;\n"
# one line for each theorem: its name and its statement, all abbreviations expanded
SHOW = """fun show (name, th) =
  let val text = PolyML.makestring (BasePrint.formula (BasePedestal.concl th))
  in print ("@@" ^ name ^ " " ^ text ^ "\\n") end;
"""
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
    def test_same_theorems(self):
        def rows(files, code):
            status, out = poly(files, QUIET + SHOW + code)
            self.assertEqual(status, 0, out[-3000:])
            self.assertIn(END, out)
            return [line[2:].split(" ", 1) for line in out.splitlines() if line.startswith("@@")]
        sml = rows(LIBRARY, "val _ = List.app show (List.filter (fn (n, _) => not (List.exists (fn (a, _) => a = n) BaseLanguage.axioms)) "
                            "(BaseTheorems.theorems @ BasePairs.theorems @ BaseLibrary.theorems ()));")
        text = rows(READER, 'val _ = BaseReader.read "base/theories/relations.base";\nval _ = List.app show (BaseReader.theorems ());')
        self.assertEqual(len(text), len({name for name, _ in text}))
        self.assertGreater(len(text), 0)
        self.assertEqual(sorted({tuple(row) for row in sml}), sorted(tuple(row) for row in text))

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
