"""tools/libraries.py with a small system: A uses B and C, and both use D (the diamond)."""
import contextlib
import io
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.libraries import Checker, System, Wrong, reads_proofs, statements   # noqa: E402

FILES = {
    "before.ML": 'use "shared/libs/libraries.ML";\nval base = 1;\n',
    "shared/libs/libraries.ML": (ROOT / "program/shared/libs/libraries.ML").read_text(encoding="utf-8"),
    "all.ML": '(* everything *)\nval use = Libraries.load;\nuse "A.ML";\nuse "E.ML";\n',
    "A.ML": 'use "B.ML";\nuse "C.ML";\nstructure A = struct val a = B.b + C.c end;\n',
    "B.ML": 'use "D.ML";\nstructure B = struct val b = D.d end;\n',
    "C.ML": 'use "D.ML";\nstructure C = struct val c = D.d end;\n',
    "D.ML": '(* first *)\nstructure D = struct val d = String.size (valOf (TextIO.inputLine (TextIO.openIn "D.txt"))) end;\n',
    "D.txt": "text\n",
    "E.ML": "structure E = struct end;\n",
}


class TestLibraries(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        for name, text in FILES.items():
            self.write(name, text)

    def write(self, name, text):
        path = self.root / "program" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def checker(self):
        system = System("toy", self.root / "program", {"top": "all.ML", "before": "before.ML", "save": 3, "kept": 12})
        checker = Checker(system, self.root / "memory", self.root / "build")
        checker.again = False
        return checker

    def check(self, **options):
        """(exit code, the libraries that were loaded, in order, what was printed)"""
        out = io.StringIO()
        report = self.root / "build/toy.new.report"
        report.unlink(missing_ok=True)
        with contextlib.redirect_stdout(out):
            code = self.checker().run(**options)
        lines = report.read_text().splitlines() if report.exists() else []
        return code, [line.split()[1][0] for line in lines if line.startswith("passed ")], out.getvalue()

    def stale(self):
        return sorted(f[0] for f in self.checker().work()[3])

    def test_only_what_a_change_can_affect_is_checked(self):
        code, loaded, out = self.check()
        self.assertEqual((code, loaded), (0, list("DBCAE")), out)            # D once, though B and C use it
        self.assertEqual(self.check()[:2], (0, []))
        self.write("C.ML", FILES["C.ML"].replace("D.d", "D.d + 1"))
        self.assertEqual(self.stale(), ["A", "C"])
        code, loaded, out = self.check()
        self.assertEqual((code, loaded[-2:]), (0, ["C", "A"]), out)
        self.assertNotIn("E", loaded)
        self.write("D.txt", "another text\n")                                # a file that D reads
        self.assertEqual(self.stale(), ["A", "B", "C", "D"])
        self.write("D.txt", FILES["D.txt"])
        self.write("C.ML", FILES["C.ML"])
        self.write("D.ML", FILES["D.ML"].replace("first", "a comment"))      # nothing that is compiled has changed
        self.assertEqual(self.stale(), [])

    def test_a_state_replaces_unchanged_libraries(self):
        slow = "val () = OS.Process.sleep (Time.fromMilliseconds 3100);\n"
        self.write("D.ML", FILES["D.ML"] + slow)
        self.assertEqual(self.check()[0], 0)
        self.write("A.ML", FILES["A.ML"] + "val more = A.a;\n")
        code, loaded, out = self.check()
        self.assertEqual((code, "D" in loaded, loaded[-1]), (0, False, "A"), out)
        self.write("D.ML", FILES["D.ML"].replace("String.size", "1 + String.size"))
        self.assertEqual(self.check()[1], list("DBCA"))                      # a state with the old D does not count

    def test_a_library_that_fails_is_not_remembered(self):
        self.write("B.ML", FILES["B.ML"].replace("D.d", 'raise Fail "no proof"'))
        code, loaded, out = self.check()
        self.assertEqual((code, loaded), (1, ["D"]))
        self.assertIn("B.ML", out)
        self.assertIn("no proof", out)
        self.assertEqual(self.stale(), ["A", "B", "C", "E"])

    def test_files_see_every_library(self):
        test = self.root / "test.ML"
        test.write_text('val () = print ("sum " ^ Int.toString (A.a + base) ^ "\\n"); structure X = E;\n')
        for _ in range(2):
            code, _, out = self.check(files=[test])
            self.assertEqual(code, 0, out)
            self.assertIn("sum 11", out)
        test.write_text("val () = raise Fail \"wrong\";\n")
        self.assertEqual(self.check(files=[test])[0], 1)

    def test_circles_and_missing_uses_are_refused(self):
        for file, uses, message in (("D.ML", "A.ML", "uses A.ML uses B.ML uses D.ML"), ("D.ML", "D.ML", "D.ML uses D.ML")):
            with self.subTest(message):
                self.write(file, f'use "{uses}";\n' + FILES[file])
                with self.assertRaisesRegex(Wrong, "circular use: .*D.ML uses"):
                    self.checker()
                self.write(file, FILES[file])
        self.write("C.ML", FILES["C.ML"].replace('use "D.ML";\n', ""))
        with self.assertRaisesRegex(Wrong, "C.ML names D and does not use D.ML"):
            self.checker()

    def test_only_the_statements_of_a_theory_file_reach_its_users(self):
        text = ("theory MKTD1A;\n# a comment\ndefinition def_x : X = {};\n"
                "lemma one : X = X\nproof\n have a : T proof show T by top; qed;\n show X = X by refl;\nqed;\n"
                "rule two [x] : T proof show T by top; qed;\nlemma three : T by top;\n")
        given = statements(text)
        self.assertEqual(given, statements(text.replace("have a : T proof show T by top; qed;\n show", "show")))
        for change in (("lemma one : X = X", "lemma one : X = {}"), ("X = {}", "X = V"), ("[x] : T proof show", "[x] : T proof have a : T by top; show"),
                       ("lemma three : T", "lemma three : ~F")):
            self.assertNotEqual(given, statements(text.replace(*change)), change)

    MKTDS = ('theory MKTDS;\n# proof of nothing\ndefinition d(A) "a proof; of d" : A = A;\nscheme s "" : P --> P if x not free in P\n'
             "proof\n p = assume (P);\n done = impI (P) p;\nqed done;\n"
             'theorem t "its proof; and more" : isSet(d) proof a = scheme s; b = theorem u; qed b;\ndiscouraged t : proof-step;\n')

    def test_only_the_statements_of_a_mktds_file_reach_its_users(self):
        given = statements(self.MKTDS)
        self.assertEqual(given.split(";")[-2].split(), ["discouraged", "t", ":", "proof-step"])
        for change in (("p = assume (P);\n", ""), ("qed done", "qed other"), ("a = scheme s; ", ""), ("qed b", "qed a")):
            self.assertEqual(given, statements(self.MKTDS.replace(*change)), change)
        for change in (("P --> P", "P --> Q"), ("if x", "if y"), ("isSet(d)", "isSet(e)"), ("A = A", "A in A"), ("and more", "or less"), ("proof-step", "weaker")):
            self.assertNotEqual(given, statements(self.MKTDS.replace(*change)), change)

    def test_who_reads_proofs(self):
        self.assertFalse(reads_proofs("a.mktds", self.MKTDS))                # a theorem that uses a scheme
        self.assertTrue(reads_proofs("a.mktds", self.MKTDS.replace("p = assume (P);", "p = scheme r [P := (P)];")))
        self.assertFalse(reads_proofs("a.ML", 'val t = MKTDSTheoryFiles.theorem "t";'))
        self.assertTrue(reads_proofs("a.ML", 'val s = MKTDSTheoryFiles.scheme_proof "s";'))

    def mktds(self, **changes):
        """R reads the .mktds files; U and V use T; W uses U; only V needs the proof of the scheme s in T."""
        files = {"R.ML": "val () = Libraries.read := (fn _ => ());\n", "T.mktds": self.MKTDS.replace("b = theorem u; qed b", "qed a"),
                 "U.mktds": 'theory MKTDS; use "T.mktds";\ntheorem u "" : isSet(d) proof a = theorem t; qed a;\n',
                 "V.mktds": 'theory MKTDS;\nuse "T.mktds";\nscheme v "" : P --> P proof a = scheme s; qed a;\n',
                 "W.ML": 'use "U.mktds";\nstructure W = struct end;\n',
                 "all.ML": 'val use = Libraries.load;\nuse "R.ML";\nuse "T.mktds";\nuse "U.mktds";\nuse "V.mktds";\nuse "W.ML";\n'}
        for name, text in {**files, **{k.replace("_", "."): v for k, v in changes.items()}}.items():
            self.write(name, text)
        system = System("mktds", self.root / "program", {"top": "all.ML", "before": "before.ML", "reader": "R.ML"})
        checker = Checker(system, self.root / "memory", self.root / "build")
        checker.again = False
        return checker

    def test_a_new_proof_in_a_mktds_file(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(self.mktds().run(), 0, out)
            text = (self.root / "program/T.mktds").read_text()
            stale = {name: self.mktds(T_mktds=text.replace(*change)).work()[3] for name, change in
                     {"proof": ("p = assume (P);", "p = assume (P); q = p;"), "statement": ("isSet(d)", "isSet(d(d))"), "comment": ("nothing", "all")}.items()}
        self.assertEqual(stale, {"proof": {"T.mktds", "V.mktds"}, "statement": {"T.mktds", "U.mktds", "V.mktds", "W.ML"}, "comment": set()})

    def test_missing_uses_and_names_twice_in_mktds_files(self):
        for changes, message in (({"U_mktds": 'theory MKTDS;\ntheorem u "" : Bot proof a = theorem t; qed a;\n'}, "U.mktds names t and does not use T.mktds"),
                                 ({"U_mktds": 'theory MKTDS;\ntheorem u "" : isSet(d) proof a = b; qed a;\n'}, "U.mktds names d and does not use T.mktds"),
                                 ({"U_mktds": 'theory MKTDS;\nuse "T.mktds";\ntheorem t "" : Bot proof a = b; qed a;\n'}, "T.mktds and U.mktds both have a theorem or scheme t"),
                                 ({"R_ML": 'define_term ("code_x", ["a"], a);\n', "U_mktds": 'theory MKTDS;\n', "T_mktds": 'theory MKTDS;\ndefinition e "" : code_x(e);\n',
                                   "V_mktds": "theory MKTDS;\n", "W_ML": 'val t = MKTDSTheoryFiles.theorem "u"; use "U.mktds";\n'}, None),
                                 ({"T_mktds": "theory MKTDS;\n" + 'theorem t "" : Bot proof a = b; qed a;\n', "U_mktds": "theory MKTDS;\n", "V_mktds": "theory MKTDS;\n",
                                   "W_ML": 'val t = MKTDSTheoryFiles.theorem "t";\n'}, "W.ML names t and does not use T.mktds")):
            with self.subTest(message):
                if message is None:
                    self.mktds(**changes)       # the reader comes before each .mktds file
                else:
                    with self.assertRaisesRegex(Wrong, message):
                        self.mktds(**changes)

    def test_a_try_leaves_the_users_out(self):
        self.assertEqual(self.check()[0], 0)
        self.write("C.ML", FILES["C.ML"].replace("D.d", "D.d + 1"))
        code, loaded, out = self.check(forced=["C.ML"], only=True)
        self.assertEqual((code, loaded[-1], "A" in loaded, "E" in loaded), (0, "C", False, False), out)
        self.assertIn("no replacement for `check`: it leaves out 1 libraries", out)
        self.assertEqual(self.stale(), ["A"])                                # C is remembered, A is still to be checked

    def test_a_theory_file_is_loaded_after_its_reader(self):
        self.write("R.ML", "structure R = struct end;\n")
        self.write("T.mktd1", "theory T;\n")
        self.write("all.ML", 'use "R.ML";\nuse "T.mktd1";\n')
        system = System("toy", self.root / "program", {"top": "all.ML", "before": "before.ML", "reader": "R.ML"})
        self.assertEqual(system.uses["T.mktd1"], ["R.ML"])                   # so a changed reader comes first, and T is checked again

    def test_the_loader_refuses_circles_too(self):
        # Without tools/libraries.py: the pages load the libraries with the loader alone.
        self.write("D.ML", 'use "A.ML";\n' + FILES["D.ML"])
        from tools.polyml import run_polyml
        code, out, err = run_polyml(f'OS.FileSys.chDir "{self.root / "program"}";\nuse "shared/libs/libraries.ML";\n'
                                    'val use = Libraries.load;\nval () = use "A.ML" handle e => print ("refused: " ^ exnMessage e ^ "\\n");')
        self.assertIn("refused: ", out + err)
        self.assertIn("A.ML uses B.ML uses D.ML uses A.ML", out + err)


if __name__ == "__main__":
    unittest.main()
