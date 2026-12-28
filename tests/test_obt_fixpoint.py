#!/usr/bin/env python3
"""The fixpoint of docs/want/SELF_HOSTING_PLAN.md: the program that obt_extract.ML writes from
program/obt/obt_type_checker.obt writes, from the same file, the same program. The extractor in that file
(extract) also gives the text or the error of obt_extract.ML on every .obt file of the repository
and on texts that it refuses or that are easy to get wrong, and the search for left sides that a program cannot decide (leftProblems)
finds in all of them what obt_left_sides.ML finds."""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test_obt_extract import LEFT_SIDES  # noqa: E402
from test_obt_type_checker_obt import OBT_DIR, REPO_DIR, run, whole_files  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402

EXTRACT = r"""
val plain = codeName;
val termT = ty "Tm";
val labelled = now (C ("Prod", [nameT, termT]));
fun ours terms text =
  (case Self.s_extract [now (name "Self"), delay (fn () => Self.s_read [now (name text)]),
                        now (list labelled (List.map (fn (l, t) => C ("pair", [nameT, termT, now (name l), now (tm t)])) terms))] of
       C ("ok", [_, v]) => "TEXT " ^ plain (force v)
     | C ("err", [_, m]) => "ERROR " ^ plain (force m)
     | v => "STUCK " ^ show v);
fun theirs terms text =
  ("TEXT " ^ ObtExtract.program "Self" (T.read text) terms)
  handle ObtExtract.ExtractError m => "ERROR " ^ m | T.ObtError m => "ERROR " ^ m;
fun compare (label, terms, text) =
  let val a = ours terms text val b = theirs terms text
  in print ((if a = b then "SAME " else "DIFFER ") ^ label ^ " " ^ hd (String.fields (fn c => c = #"\n") (String.substring (b, 0, Int.min (size b, 90)))) ^ "\n") end;
fun file path = let val f = TextIO.openIn path in TextIO.inputAll f before TextIO.closeIn f end;
"""

PROBLEMS = r"""
PolyML.use "OBT_DIR/obt_files.ML";
PolyML.use "OBT_DIR/obt_warnings.ML";
PolyML.use "OBT_DIR/obt_left_sides.ML";
fun ourProblems text =
  case Self.s_read [now (name text)] of
      C ("ok", [_, bs]) =>
        (case Self.s_leftProblems [bs] of
             C ("ansProblems", [ms]) => List.map codeName (items (force ms))
           | v => ["ANSWER " ^ show v])
    | v => ["READ " ^ show v];
fun theirProblems text = List.map (fn { function, problem } => function ^ ": " ^ problem) (ObtLeftSides.problems [] (T.read text));
fun compareProblems text =
  let val a = ourProblems text val b = theirProblems text
  in print ((if a = b then "SAME " else "DIFFER ours: " ^ String.concatWith "; " a ^ " theirs: ") ^ String.concatWith "; " b ^ "\n") end;
"""

# texts that the reader or the extractor refuses, with a part of the message, or None where there is a program
ADD = 'Const g (a : Nat) (b : Nat) |- (g a b) : Nat ; Computation '
PLUS = ('Const plus (m : Nat) (n : Nat) |- (plus m n) : Nat ; Computation (n : Nat) |- (plus 0 n) =COMP= n : Nat ; '
        '(m : Nat) (n : Nat) |- (plus (succ m) n) =COMP= (succ (plus m n)) : Nat ; End ; ')
TIMES = ADD + '(b : Nat) |- (g 0 b) =COMP= 0 : Nat ; (a : Nat) (b : Nat) |- (g (succ a) b) =COMP= %s : Nat ; End ;'
CASES = [
    ('Type T Computation (n : Nat) |- (f n) =COMP= n : Nat ; End ; Thm f : Nat := 0 ;', "f is defined twice"),
    ('abbrevTerm f : Nat := 0 ; Type T Computation (n : Nat) |- (f n) =COMP= n : Nat ; End ;', "f is defined twice"),
    ('Const f (n : Nat) |- (f n) : Nat ; Computation (n : Nat) |- (f n) =COMP= n : Nat ; End ; Thm f : Nat := 0 ;', "is defined twice"),
    ('Type T Computation (n : Nat) |- n =COMP= n : Nat ; End ;', "not a symbol"),
    ('Type T Computation (C (y : Nat) : type) (m : Nat) |- (E (y. (C 0)) m) =COMP= m : Nat ; End ;', "not its bound names"),
    ('Type T Computation (m : Nat) |- (E (y. z. (pair y z)) m) =COMP= m : Nat ; End ;', "a pattern under a binder"),
    # a definition is no form of a value: directly, inside a form, a theorem; an earlier error comes first; the other way round it is used
    ('abbrevTerm one : Nat := (succ 0) ; Const f (n : Nat) |- (f n) : Nat ; Computation (f one) =COMP= 5 : Nat ; End ;',
     "the left side of a rule for f looks for one, which is computed"),
    ('Const f (n : Nat) |- (f n) : Nat ; Computation (f 0) =COMP= 0 : Nat ; (f (succ two)) =COMP= 5 : Nat ; End ; Thm two : Nat := 2 ;',
     "rule for f looks for two"),
    ('abbrevTerm one : Nat := (succ 0) ; Type T Computation (m : Nat) |- (E (y. z. (pair y z)) m) =COMP= m : Nat ; (E one m) =COMP= m : Nat ; End ;',
     "a pattern under a binder"),
    ('abbrevTerm one : Nat := (succ 0) ; Const f (n : Nat) |- (f n) : Nat ; Computation (n : Nat) |- (f (succ n)) =COMP= one : Nat ; End ;', None),
    # the rules of plus, with other names; the same in another order; with the names crossed; with another end
    (ADD + '(b : Nat) |- (g 0 b) =COMP= b : Nat ; (a : Nat) (b : Nat) |- (g (succ a) b) =COMP= (succ (g a b)) : Nat ; End ;', None),
    (ADD + '(a : Nat) (b : Nat) |- (g (succ a) b) =COMP= (succ (g a b)) : Nat ; (b : Nat) |- (g 0 b) =COMP= b : Nat ; End ;', None),
    (ADD + '(b : Nat) |- (g 0 b) =COMP= b : Nat ; (a : Nat) (b : Nat) |- (g (succ a) b) =COMP= (succ (g b a)) : Nat ; End ;', None),
    (ADD + '(b : Nat) |- (g 0 b) =COMP= b : Nat ; (a : Nat) (b : Nat) |- (g (succ a) b) =COMP= (succ (h a b)) : Nat ; End ;', None),
    # a premise twice, names with _ and ', numerals, 0 and succ with rules
    ('Const g (a : Nat) (b : Nat) |- (g a b) : Nat ; Computation (u_1 : Nat) |- (g u_1 u_1) =COMP= u_1 : Nat ; End ;', None),
    ("Thm a' : Nat := (f (x. y. (pair x y)) 12 (succ z)) ;", None),
    ('Const k (a : Nat) |- (k a) : Nat ; Computation (k 2) =COMP= 103 : Nat ; End ;', None),
    ('Const succ (a : Nat) |- (succ a) : Nat ; Computation (a : Nat) |- (succ a) =COMP= 0 : Nat ; End ; Thm b : Nat := 3 ;', None),
    # the rules of times; with an addition that is not recognized; with the names crossed
    (PLUS + TIMES % "(plus b (g a b))", None),
    (PLUS + TIMES % "(minus b (g a b))", None),
    (PLUS + TIMES % "(plus a (g a b))", None),
    ("Const succ (a : Nat) |- (succ a) : Nat ; Computation (a : Nat) |- (succ (succ a)) =COMP= a : Nat ; End ; " + PLUS, None),
    # arguments that a rule gives as its value: only given; also needed in another way; in two places; under a binder
    ('Const h (a : Nat) (b : Nat) (c : Nat) (e (x : Nat) : Nat) |- (h a b c (x. (e x))) : Nat ; Computation '
     '(b : Nat) (c : Nat) (e (x : Nat) : Nat) |- (h 0 b c (x. (e x))) =COMP= b : Nat ; '
     '(b : Nat) (c : Nat) (e (x : Nat) : Nat) |- (h 1 b c (x. (e x))) =COMP= c : Nat ; '
     '(b : Nat) (c : Nat) (e (x : Nat) : Nat) |- (h 2 b c (x. (e x))) =COMP= (e c) : Nat ; End ; '
     'Const m (a : Nat) (b : Nat) |- (m a b) : Nat ; Computation (a : Nat) |- (m a a) =COMP= a : Nat ; End ; '
     'Thm t : Nat := (h (k 1) (k 2) (k 3) (x. (m (k x) (k 4)))) ;', None),
    ('', None),
    ('Thm a : Nat ;', "expected :="),
]


class TestObtFixpoint(unittest.TestCase):
    def test_fixpoint(self):
        out = run(EXTRACT + r"""
val mine = ours [] text;
val _ = print (if mine = "TEXT " ^ code then "FIXPOINT\n" else "NO FIXPOINT\n");
""")
        self.assertIn("REJECTED=0", out, out[-3000:])
        self.assertIn("\nFIXPOINT", "\n" + out, out[-3000:])

    def test_files_and_texts(self):
        files = [f for f in whole_files() if os.path.basename(f) != "obt_type_checker.obt"]
        terms = ('[("one", T.Sym ("succ", [([], T.Sym ("0", []))])), ("two", T.Sym ("ones", [])), '
                 '("hidden", T.Sym ("f", [(["x", "x", "y"], T.Var "x")]))]')
        body = "".join('val _ = compare ("file", %s, file "%s");\n' % (terms, f) for f in files)
        body += "".join('val _ = compare ("text", [], "%s");\n' % text for text, _ in CASES)
        lines = [l for l in run(EXTRACT + body).splitlines() if l.startswith(("SAME ", "DIFFER "))]
        self.assertEqual([l for l in lines if l.startswith("DIFFER")], [])
        self.assertEqual(len(lines), len(files) + len(CASES))
        for line, (text, message) in zip(lines[len(files):], CASES):
            self.assertTrue(line.startswith("SAME text TEXT") if message is None
                            else line.startswith("SAME text ERROR") and message in line, (text, line))

    def problems(self, texts):
        """what both searches find in each text (an SML expression): the messages, joined"""
        texts = list(texts)
        out = run(EXTRACT + PROBLEMS + "".join("val _ = compareProblems (%s);\n" % t for t in texts), timeout=300)
        lines = [l for l in out.splitlines() if l.startswith(("SAME ", "DIFFER "))]
        self.assertEqual([l for l in lines if l.startswith("DIFFER")], [], out[-3000:])
        self.assertEqual(len(lines), len(texts), out[-3000:])
        return [l[len("SAME "):] for l in lines]

    def test_left_sides(self):
        for found, (text, words) in zip(self.problems(sml_string(text) for text, _ in LEFT_SIDES), LEFT_SIDES):
            with self.subTest(text):
                if words is None:
                    self.assertEqual(found, "")
                else:
                    self.assertIn(words, found)

    def test_left_sides_of_the_files(self):
        files = whole_files()
        found = dict(zip(map(os.path.basename, files), self.problems(f'file "{f}"' for f in files)))
        # [WHY] The search is compared on files with problems too, and it finds none in the files that are compiled.
        self.assertIn("an argument of (ap_type ", found["hiobtt.obt"])
        for name in ("obt_type_checker.obt", "hello.obt", "calculator.obt", "programs.obt"):
            self.assertEqual(found[name], "", name)


if __name__ == "__main__":
    unittest.main()
