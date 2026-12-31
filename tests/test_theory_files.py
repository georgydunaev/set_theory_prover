#!/usr/bin/env python3
"""Theory files that use others: tools/theory_files.py, program/obt/obt_files.ML and the commands."""

import contextlib
import io
import json
import os
import sys
import tempfile
import unittest
from unittest import mock

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_DIR)
from tools import file_commands as cli, theory_check  # noqa: E402
from tools import theory_files, theory_states  # noqa: E402

NAT = """
Type Nat Formation Nat : type ; Introduction 0 : Nat ; (n : Nat) |- (succ n) : Nat ; End ;
Type Id (A : type)
  Formation (x : A) (y : A) |- (Id A x y) : type ;
  Introduction (x : A) |- (refl x) : (Id A x x) ;
End ;
Type Pi (A : type) (B(x : A) : type)
  Formation (Pi (x : A) -> (B x)) : type ;
  Introduction (b(x : A) : (B x)) |- (fn (x : A) => (b x)) : (Pi (x : A) -> (B x)) ;
  Elimination (f : (Pi (x : A) -> (B x))) (a : A) |- (f a) : (B a) ;
End ;
Const double (n : Nat) |- (double n) : Nat ;
  Computation (double 0) =COMP= 0 : Nat ; (n : Nat) |- (double (succ n)) =COMP= (succ (succ (double n))) : Nat ;
End ;
"""
FILES = {
    "nat.obt": NAT,
    "left.obt": 'use "nat.obt";\nThm same : (Pi (x : Nat) -> (Id Nat x x)) := (fn (x : Nat) => (refl x)) ;\n'
                "abbrevPrf zero : (Id Nat 0 0) := (refl 0) ;\n",
    "right.obt": '# a comment first\nuse "nat.obt";  # and one here\nSchema self (A : type) (x : A) : (Id A x x) := (refl x) ;\n',
    # nat.obt is reached twice; a theorem is applied, a schema is cited, a definition of a used file computes
    "both.obt": 'use "left.obt";\nuse "right.obt";\nThm a : (Id Nat 2 2) := (same 2) ;\nThm b : (Id Nat 1 1) := (self Nat 1) ;\n'
                "Thm c : (Id Nat (double 2) 4) := (refl 4) ;\nThm d : (Id Nat 0 0) := zero ;\n",
    "wrong_use.obt": 'use "left.obt";\nThm a : (Id Nat 1 2) := (same 1) ;\n',
    "opaque.obt": 'use "nat.obt";\nThm two : Nat := 2 ;\n',
    # a theorem is its statement, in its own file as in another one
    "opens.obt": 'use "opaque.obt";\nThm a : (Id Nat two 2) := (refl 2) ;\n',
    "false.obt": 'use "nat.obt";\nThm bad : (Id Nat 0 1) := (refl 0) ;\n',
    "uses_false.obt": 'use "false.obt";\nThm worse : (Id Nat 0 1) := bad ;\n',
    "cycle_a.obt": 'use "cycle_b.obt";\n',
    "cycle_b.obt": 'use "cycle_a.obt";\n',
    "missing.obt": 'use "no_such_file.obt";\n',
    "late.obt": NAT + 'use "left.obt";\n',
    "twice.obt": 'use "left.obt";\nThm same : Nat := 0 ;\n',
    "left_again.obt": 'use "nat.obt";\nThm same : Nat := 0 ;\n',
    "clash.obt": 'use "left.obt";\nuse "left_again.obt";\nThm a : Nat := same ;\n',
    "left_const.obt": 'use "nat.obt";\nConst k k : Nat ; End ;\n',
    "right_const.obt": 'use "nat.obt";\nConst k k : (Id Nat 0 0) ; End ;\n',
    "const_clash.obt": 'use "left_const.obt";\nuse "right_const.obt";\nThm a : Nat := k ;\n',
    "left_type.obt": 'use "nat.obt";\nType S Formation S : type ; Introduction s : S ; End ;\n',
    "right_type.obt": 'use "nat.obt";\nType S Formation S : type ; Introduction r : S ; End ;\n',
    "type_clash.obt": 'use "left_type.obt";\nuse "right_type.obt";\nThm a : S := r ;\n',
    "axiom.obt": 'use "nat.obt";\nAxm wrong : (Id Nat 0 1) ;\n',
    "uses_axiom.obt": 'use "axiom.obt";\nThm bad : (Id Nat 0 1) := wrong ;\n',
    "assumes.obt": 'use "nat.obt";\nConst oops oops : (Id Nat 0 1) ; End ;\nThm bad : (Id Nat 0 1) := oops ;\n',
    "uses_assumed.obt": 'use "assumes.obt";\nThm worse : (Id Nat 0 1) := bad ;\n',
    "program.obt": 'use "nat.obt";\nConst answer answer : Nat ; Computation answer =COMP= (double 3) : Nat ; End ;\n',
}


class TestTheoryFiles(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.dir = tmp.name
        for name, text in FILES.items():
            with open(os.path.join(cls.dir, name), "w", encoding="utf-8") as f:
                f.write(text)

    def setUp(self):
        for module, name in ((theory_files, "STORE"), (theory_files, "SHARED_STORE"), (theory_files, "WRITTEN"), (theory_states, "STORE")):
            store = tempfile.TemporaryDirectory()
            self.addCleanup(store.cleanup)
            patch = mock.patch.object(module, name, store.name)
            patch.start()
            self.addCleanup(patch.stop)

    def path(self, name):
        return os.path.join(self.dir, name)

    def write(self, name, text):
        with open(self.path(name), "w", encoding="utf-8") as f:
            f.write(text)

    def verdicts(self, name, **options):
        blocks = theory_check.obt_verdicts(self.path(name), **options)
        self.assertIsNotNone(blocks)
        return blocks

    def problems(self, name):
        return [b["problem"] for b in self.verdicts(name) if b["problem"]]

    def test_a_file_cites_the_files_it_uses(self):
        blocks = self.verdicts("both.obt")
        self.assertEqual([(b["block"], b["kind"], b["problem"]) for b in blocks],
                         [(n, "theorem", None) for n in "abcd"])  # only its own blocks

    def test_rejected(self):
        for name, words in {
                "wrong_use.obt": "is not", "opens.obt": "is not", "uses_false.obt": "where bad is rejected",
                "cycle_a.obt": "files use each other", "missing.obt": "No such file",
                "late.obt": "before the first block", "twice.obt": "declared twice",
                "clash.obt": "declared twice",
                "const_clash.obt": "do not fit together",
                "type_clash.obt": "S is already declared"}.items():
            with self.subTest(name):
                problems = self.problems(name)
                self.assertEqual(len(problems), 1, problems)
                self.assertIn(words, problems[0])

    def test_the_axioms_of_used_files_are_reported(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(cli.check_obt(self.path("uses_axiom.obt")), 0)
        self.assertIn("1 theorem proved, 0 blocks rejected, with 1 assumption: 1 axiom (wrong)", out.getvalue())
        self.assertIn("theory: the rules of nat.obt, axiom.obt (axioms: wrong)", out.getvalue())

    def test_the_verdict_names_the_assumed_constants(self):
        """GitHub #347: a constant without a computation rule is an assumption, also one of a used file."""
        for name in ("assumes.obt", "uses_assumed.obt"):
            out, report = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(cli.check_obt(self.path(name)), 0)
            self.assertIn("with 1 assumption: 1 constant (oops)", out.getvalue().splitlines()[0])
            self.assertIn("(assumed constants: oops)", out.getvalue().splitlines()[1])
            with contextlib.redirect_stdout(report):
                cli.check_obt(self.path(name), as_json=True)
            self.assertEqual([(a["name"], a["kind"], os.path.basename(a["file"])) for a in json.loads(report.getvalue())["assumptions"]],
                             [("oops", "constant", "assumes.obt")])
        # constants that call each other, a constant that a rule mentions below its first symbol, a comment, a string
        self.assertEqual(theory_files.assumed_constants(
            'Const f (n : Nat) |- (f n) : Nat ; and g (n : Nat) |- (g n) : Nat ; and h h : Nat ;\n'
            '  Computation (n : Nat) |- (f n) =COMP= (h n) : Nat ; (x : S) |- (In x g) =COMP= T : prop ; End ;\n'
            '# Const no no : Nat ; End ;\nThm t : String := "Const no no : Nat ; End ;" ;\nConst k k : Nat ; End ;'), ["h", "k"])

    def test_a_used_file_is_checked_once_until_a_text_changes(self):
        checked = []
        check = theory_check.obt_check

        def counted(files, paths, *rest, **options):
            checked.extend(paths)
            return check(files, paths, *rest, **options)
        with mock.patch.object(theory_check, "obt_check", counted):
            self.verdicts("both.obt")
            self.assertEqual(len(checked), 4)
            checked.clear()
            self.verdicts("both.obt")
            self.assertEqual(len(checked), 1)
            checked.clear()
            self.verdicts("both.obt", recheck=False)
            self.assertEqual(len(checked), 0)
            files = theory_files.Files()
            self.verdicts("both.obt", fresh=True, files=files)
            self.verdicts("right.obt", fresh=True, files=files)
            self.assertEqual(len(checked), 4)
            # what is added to nat.obt, on which every file stands; the number of files that are checked again, nat.obt and both.obt always
            for added, number in (("Thm one : Nat := 1 ;\n", 2), ("Axm one : Nat ;\n", 4), ("abbrevTerm one : Nat := 1 ;\n", 4)):
                checked.clear()
                try:
                    self.write("nat.obt", NAT + added)
                    self.verdicts("both.obt")
                finally:
                    self.write("nat.obt", NAT)
                self.assertEqual(len(checked), number, added)

    def test_only_what_a_file_sees_of_another_makes_it_be_checked_again(self):
        base = ('use "nat.obt";\nabbrevTerm three : Nat := 3 ;\nThm same : (Pi (x : Nat) -> (Id Nat x x)) := (fn (x : Nat) => (refl x)) ;\n'
                'Const k k : Nat ; Computation k =COMP= 3 : Nat ; End ;\nabbrevPrf zero : (Id Nat 0 0) := (refl 0) ;\n'
                'Schema self (A : type) (x : A) : (Id A x x) := (refl x) ;\n')
        user = 'use "edited.obt";\nThm t : (Id Nat three k) := (self Nat 3) ;\nThm u : (Id Nat 0 0) := zero ;\n'
        # an edit of edited.obt; is its user checked again; the problem of the user then
        edits = [("# a comment ; Thm no : := \"\n" + base, False, None),
                 (base.replace("(fn (x : Nat) => (refl x))", "(fn (y : Nat) =>  (refl y))"), False, None),    # a proof of a Thm
                 (base.replace(":= (refl 0)", ":= (self' Nat 0)"), False, "zero is rejected"),    # a wrong proof of an abbrevPrf
                 (base.replace(":= (refl x) ;", ":= (refl (x) ;"), False, "is rejected"),    # a proof that cannot be read
                 (base.replace("three : Nat := 3", "three : Nat := 2"), True, "is not"),    # the body of a definition
                 (base.replace("three : Nat := 3", "three : Nat := (succ 2)"), True, None),
                 (base.replace("k =COMP= 3", "k =COMP= 4"), True, "is not"),    # a computation rule
                 (base.replace("zero : (Id Nat 0 0) := (refl 0)", "zero : (Id Nat 1 1) := (refl 1)"), True, "expected (Id Nat 0 0)"),    # a statement
                 (base.replace("(A : type) (x : A)", "(A : type) (y : A)").replace("(Id A x x) := (refl x)", "(Id A y y) := (refl y)"), True, None),
                 (base.replace("Thm same", "Thm other"), False, None),    # a theorem that the user does not name
                 (base.replace("(Pi (x : Nat) -> (Id Nat x x))", "(Pi (x : Nat) -> (Id Nat x three))"), False, "same is rejected"),
                 (base.replace("Schema self", "Schema self2"), True, "self"),    # a theorem that it names
                 (base.replace("abbrevPrf zero", "Thm zero"), True, None),
                 (base.replace(":= (refl 0) ;", ";").replace("abbrevPrf zero", "Axm zero"), True, None),    # a theorem becomes an axiom
                 ("\n".join(base.split("\n")[:1] + base.split("\n")[2:5] + base.split("\n")[1:2] + base.split("\n")[5:]), True, None)]    # the order
        for name, text in (("edited.obt", base), ("user.obt", user)):
            self.write(name, text)
            self.addCleanup(os.remove, self.path(name))
        self.assertEqual(self.problems("user.obt"), [])
        before = theory_files.Files().key(self.path("user.obt"))
        for text, again, problem in edits:
            with self.subTest(text):
                self.assertNotEqual(text, base)
                self.write("edited.obt", text)
                self.assertEqual(theory_files.Files().key(self.path("user.obt")) != before, again)
                kept = [b["problem"] for b in self.verdicts("user.obt", recheck=False) if b["problem"]]
                self.assertEqual(kept, [b["problem"] for b in self.verdicts("user.obt", fresh=True) if b["problem"]])
                self.assertTrue(any(problem in p for p in kept) if problem else not kept, kept)
        # local notation is written out in the file that opens it, so a new meaning of a sign changes the text of the user itself
        sign = 'use "nat.obt";\nNotation Signs ;\n  let two := %s ;\nEnd ;\n'
        self.write("edited.obt", sign % "2")
        self.write("user.obt", 'use "edited.obt";\nSection ;\nopen Signs ;\nThm t : (Id Nat two 2) := (refl 2) ;\nEnd ;\n')
        self.assertEqual(self.problems("user.obt"), [])
        self.write("edited.obt", sign % "1")
        self.assertIn("is not", " ".join(b["problem"] or "" for b in self.verdicts("user.obt", recheck=False)))

    def test_a_file_gets_the_statements_that_it_names(self):
        self.write("many.obt", 'use "nat.obt";\nThm p : (Id Nat 0 0) := (refl 0) ;\nThm q : (Id (Id Nat 0 0) p p) := (refl p) ;\n'
                               'Thm r : (Id Nat 1 1) := (refl 1) ;\nThm s_2 : (Id Nat 2 2) := (refl 2) ;\nThm no : (Id Nat 3 3) := (refl 3) ;\n'
                               'abbrevTerm d : (Id Nat 1 1) := r ;\nAxm ax : (Id Nat 0 1) ;\n')
        self.write("again.obt", 'use "nat.obt";\nThm no : (Id Nat 4 4) := (refl 4) ;\n')
        self.write("names.obt", 'use "many.obt";\nThm a : (Id (Id Nat 0 0) p p) := q ;\nThm b : (Id Nat 2 2) := s_2 ;\n')
        self.write("own_name.obt", 'use "many.obt";\nThm no : Nat := 0 ;\n')
        self.write("both_no.obt", 'use "many.obt";\nuse "again.obt";\nThm a : (Id (Id Nat 0 0) p p) := q ;\n')
        for name in ("many.obt", "again.obt", "names.obt", "own_name.obt", "both_no.obt"):
            self.addCleanup(os.remove, self.path(name))
        files = theory_files.Files()
        shown = files.given(self.path("names.obt"))
        self.assertEqual(files.left_out[os.path.realpath(self.path("names.obt"))], {"no"})    # p by q, r by the definition d
        self.assertNotIn("Thm no", shown[1])
        self.assertIn("Axm ax", shown[1])
        everything = theory_files.Files(stored=False)
        self.assertEqual(everything.given(self.path("names.obt")), [everything.seen_by_users(p) for p in everything.closure(self.path("names.obt"))[:-1]])
        self.assertEqual(self.problems("names.obt"), [])
        for name in ("own_name.obt", "both_no.obt"):    # a name that is declared twice is found as before
            with self.subTest(name):
                self.assertIn("declared twice", " ".join(self.problems(name)))
                self.assertEqual(self.verdicts(name), self.verdicts(name, fresh=True))
        # a statement that is left out by mistake: the check is repeated with all statements
        words = theory_files.words
        with mock.patch.object(theory_files, "words", lambda text: words(text) - ({"q"} if text.startswith("\nThm a") else set())):
            files = theory_files.Files()
            self.assertIn("q", (files.given(self.path("names.obt")), files.left_out[os.path.realpath(self.path("names.obt"))])[1])
            self.assertEqual([b["problem"] for b in self.verdicts("names.obt", files=files)], [None, None])
            self.assertEqual(files.whole_ones, {os.path.realpath(self.path("names.obt"))})

    def test_accepted_files_are_shared_between_machines(self):
        self.assertEqual(self.problems("both.obt"), [])
        with tempfile.TemporaryDirectory() as own, mock.patch.object(theory_files, "STORE", own):    # another machine
            files = theory_files.Files()
            self.assertEqual(theory_check.unchecked(files, self.path("both.obt"), fresh=False), [])
            self.assertEqual(len(os.listdir(own)), 4)
            self.assertEqual(len(theory_check.unchecked(files, self.path("both.obt"), fresh=True)), 4)
            for name in os.listdir(theory_files.SHARED_STORE):    # a file that was not written completely counts for nothing
                os.remove(os.path.join(own, name))
                with open(os.path.join(theory_files.SHARED_STORE, name), "r+", encoding="utf-8") as f:
                    f.truncate(5)
            self.assertEqual(len(theory_check.unchecked(files, self.path("both.obt"), fresh=False)), 4)

    def states(self):
        return theory_states.listed()

    def test_a_saved_state_gives_the_verdicts_of_a_check_without_it(self):
        base = 'use "nat.obt";\nabbrevTerm three : Nat := 3 ;\nThm zero : (Id Nat 0 0) := (refl 0) ;\n'
        user = 'use "right.obt";\nuse "edited.obt";\nThm t : (Id Nat three 3) := (self Nat 3) ;\nThm u : (Id Nat 0 0) := zero ;\n'
        for name, text in (("edited.obt", base), ("user.obt", user)):
            self.write(name, text)
            self.addCleanup(os.remove, self.path(name))
        used = []
        best = theory_states.best

        def noted(*arguments):
            used.append(best(*arguments))
            return used[-1]
        with mock.patch.object(theory_states, "WORTH", 1), mock.patch.object(theory_states, "best", noted):
            self.assertEqual(self.problems("user.obt"), [])
            self.assertEqual(len(self.states()), 1)
            used.clear()
            self.assertEqual(self.problems("user.obt"), [])
            self.assertEqual([n for _, n in used], [3])    # all three used files
            # an edited statement: what stands before it is taken over, the rest is not; how many files are known, and the problem
            for text, known, problem in ((base + "# a remark\n", 3, None), (base.replace("Nat := 3", "Nat := 2"), 2, "is not"),
                                         (base.replace("zero : (Id Nat 0 0) := (refl 0)", "zero : (Id Nat 1 1) := (refl 1)"), 2, "expected (Id Nat 0 0)"),
                                         (base, 3, None)):
                with self.subTest(text):
                    self.write("edited.obt", text)
                    used.clear()
                    kept = self.verdicts("user.obt")
                    self.assertEqual(used[-1][1], known)
                    used.clear()
                    self.assertEqual(kept, self.verdicts("user.obt", fresh=True))
                    self.assertEqual(used, [])    # a fresh check asks for no state
                    self.assertEqual([p for p in (b["problem"] for b in kept) if p and (not problem or problem not in p)], [])
                    self.assertEqual(any(b["problem"] for b in kept), problem is not None)
            # the hashes beside the state only choose it: also when they lie, the texts in the state decide
            self.write("edited.obt", base.replace("Nat := 3", "Nat := 2"))
            files = theory_files.Files()
            wanted = [files.digest(text) for text in files.given(self.path("user.obt"))]
            for path, about in self.states():
                with open(path + ".json", "w", encoding="utf-8") as f:
                    json.dump({**about, "used": wanted}, f)
            used.clear()
            self.assertIn("is not", self.problems("user.obt")[0])
            self.assertEqual(used[-1][1], 3)

    def test_a_state_that_is_old_or_damaged_is_not_used(self):
        def order(files):
            return files.given(self.path("both.obt"))
        with mock.patch.object(theory_states, "WORTH", 1):
            self.assertEqual(self.problems("both.obt"), [])
            (path, _), = self.states()
            files = theory_files.Files()
            self.assertEqual(theory_states.best(files, order(files)), (path, 3))
            changed = theory_files.Files()
            changed.checker[0] += b"\n"    # another type checker
            self.assertEqual(theory_states.best(changed, order(changed)), (None, 0))
            for name, value in (("poly_version", lambda: "another"), ("DRIVER", self.path("nat.obt"))):
                with mock.patch.object(theory_files, name, value):
                    other = theory_files.Files()
                    self.assertEqual(theory_states.best(other, order(other)), (None, 0))
            with open(path + ".state", "r+b") as f:    # one byte is altered
                f.seek(os.path.getsize(path + ".state") // 2)
                byte = f.read(1)
                f.seek(-1, os.SEEK_CUR)
                f.write(bytes([byte[0] ^ 1]))
            with contextlib.redirect_stderr(io.StringIO()) as message:
                self.assertEqual(self.problems("both.obt"), [])
            self.assertIn("damaged or was altered", message.getvalue())
            self.assertFalse(os.path.exists(path + ".state"))
            (path, _), = self.states()    # a new one
            # Poly/ML cannot open it, though the checksum is right
            with open(path + ".state", "wb") as f:
                f.write(b"no state")
            theory_states.add(files, path, order(files))
            self.assertEqual(self.problems("both.obt"), [])
            self.assertNotEqual(self.states()[0][0], path)

    def test_a_written_out_text_is_kept_until_what_it_depends_on_changes(self):
        sign = 'use "nat.obt";\nNotation Signs ;\n  let two := %s ;\nEnd ;\nThm p : (Id Nat 0 0) := (refl %s) ;\n'
        self.write("signs.obt", sign % ("2", "0"))
        self.write("opens_signs.obt", 'use "signs.obt";\nSection ;\nopen Signs ;\nThm t : (Id Nat two 2) := (refl 2) ;\nEnd ;\n')
        self.addCleanup(os.remove, self.path("signs.obt"))
        self.addCleanup(os.remove, self.path("opens_signs.obt"))
        path, written = os.path.realpath(self.path("opens_signs.obt")), []
        write = theory_files.theory_notation.written_out

        def text(stored=True):
            files = theory_files.Files(stored)
            files.closure(path)
            return files.texts[path]

        def counted(*arguments):
            written.append(arguments[2])
            return write(*arguments)
        with mock.patch.object(theory_files.theory_notation, "written_out", counted):
            for edit, again in ((("2", "0"), True), (("2", "0"), False), (("2", "(0)"), False), (("1", "0"), True)):
                self.write("signs.obt", sign % edit)
                written.clear()
                kept = text()
                self.assertEqual(path in written, again, edit)
                self.assertEqual(kept, text(stored=False))
            for name in os.listdir(theory_files.WRITTEN):    # a damaged text is written out again
                with open(os.path.join(theory_files.WRITTEN, name), "ab") as f:
                    f.write(b" ")
            self.assertEqual(text(), kept)

    def test_signatures(self):
        """The declarations of a text for a reader: ./obelisk signatures."""
        self.assertEqual(theory_files.signatures(
            '# the file\n\n# two values\nType B\n  Formation B : type ;  # here\n  Introduction t : B ; f : B ;\n  Elimination\n    e : B ;\nEnd ;\n'
            'Const n (b : B) |- (n b) : B ;\n  and m (b : B) |- (m b) : B ;\n  Computation (n t) =COMP= f : B ;\nEnd ;\n'
            'abbrevTerm two : S := "a ; b" ;\nThm p : (Id B t t) := (refl B t) ;\nAxm q : (Id B t f) ;\n'),
            '# two values\nType B Formation B : type ; Introduction t : B ; f : B ;\n'
            'Const n (b : B) |- (n b) : B ; and m (b : B) |- (m b) : B ;\n'
            'abbrevTerm two : S ;\nThm p : (Id B t t) ;\nAxm q : (Id B t f) ;\n')

    def test_a_text_without_proofs(self):
        self.assertEqual(theory_files.without_proofs(
            'Thm a:(S) := (f # ; no\n (x)) ;\nabbrevTerm b : S := "; # := " ; # end\nSchema c (x : S) : (P x) := (q "a;\\"b" x);\nchecked c : M ;'),
            'Thm a:(S) := 0 ; abbrevTerm b : S := "; # := " ; Schema c (x : S) : (P x) := 0 ; checked c : M ;')

    def test_files_checked_in_one_process_have_the_verdicts_of_separate_checks(self):
        paths = [self.path(n) for n in ("both.obt", "clash.obt", "const_clash.obt", "right_const.obt", "type_clash.obt", "opens.obt",
                                        "uses_false.obt")]
        together = theory_files.Files()
        theory_check.obt_check(together, paths, 110)
        for path in paths:
            with self.subTest(path):
                alone = theory_files.Files()
                theory_check.obt_check(alone, [path], 110)
                self.assertEqual(together.checked[os.path.realpath(path)], alone.checked[os.path.realpath(path)])

    def test_a_file_that_ends_the_process_takes_no_other_with_it(self):
        files = theory_files.Files()
        start = b"in case clash of"
        self.assertEqual(files.checker[-1].count(start), 1)
        files.checker[-1] = files.checker[-1].replace(
            start, b'val _ = if String.isSubstring "Thm two" text then OS.Process.exit OS.Process.failure else () ' + start)
        names = ("left.obt", "opaque.obt", "opens.obt", "right.obt", "both.obt")
        together = list(dict.fromkeys(p for n in names for p in theory_check.unchecked(files, self.path(n), fresh=True)))
        with contextlib.redirect_stderr(io.StringIO()) as messages:
            while len(together) > 1:
                together = theory_check.check_together(files, together, 110)
            answers = {n: theory_check.obt_verdicts(self.path(n), fresh=True, files=files) for n in names}
        self.assertEqual([n for n in names if answers[n] is None], ["opaque.obt", "opens.obt"])
        self.assertEqual([b["problem"] for n in names for b in answers[n] or []], [None] * 7)
        self.assertEqual(messages.getvalue().count("[COMPILE ERROR]"), 1)  # tried once on its own, not once for each user

    def test_a_verdict_is_of_one_version_of_the_checker(self):
        keys = [theory_files.Files().key(self.path("nat.obt"))]
        with mock.patch.object(theory_files, "poly_version", lambda: "another"):
            keys.append(theory_files.Files().key(self.path("nat.obt")))
        with mock.patch.object(theory_files, "DRIVER", self.path("nat.obt")):
            keys.append(theory_files.Files().key(self.path("nat.obt")))
        self.assertEqual(len(set(keys)), 3)

    def test_extract(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(cli.main(["extract", self.path("program.obt"), "answer"]), 0)
        self.assertIn("answer = 6", out.getvalue())

    def test_extract_prints_the_program_and_leaves_no_folder(self):
        out = io.StringIO()
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(tempfile, "tempdir", folder):
            with contextlib.redirect_stdout(out):
                self.assertEqual(cli.main(["extract", self.path("nat.obt")]), 0)
            self.assertEqual(os.listdir(folder), [])
        self.assertIn("structure Extracted", out.getvalue())
        self.assertIn("s_double", out.getvalue())
        self.assertNotIn("[PASS]", out.getvalue())

    def test_extract_does_not_overwrite_its_source(self):
        source = self.path("nat.obt")
        with tempfile.TemporaryDirectory() as folder:
            link, folder_link, hard = (os.path.join(folder, n) for n in ("link.sml", "folder", "hard.sml"))
            os.symlink(source, link)
            os.symlink(os.path.dirname(source), folder_link)
            os.link(source, hard)
            around = os.path.join(os.path.dirname(source), "..", os.path.basename(os.path.dirname(source)), "nat.obt")
            for target, output in ((source, source), (source, around), (source, link), (source, os.path.join(folder_link, "nat.obt")),
                                   (source, hard), (os.path.join(folder_link, "nat.obt"), source)):
                with self.subTest(target=target, output=output):
                    messages = io.StringIO()
                    with contextlib.redirect_stderr(messages):
                        self.assertEqual(cli.main(["extract", target, "-o", output]), 2)
                    self.assertIn("Output would overwrite", messages.getvalue())
        with open(source, encoding="utf-8") as f:
            self.assertEqual(f.read(), NAT)


if __name__ == "__main__":
    unittest.main()
