#!/usr/bin/env python3
"""Arguments that proofs of theory files leave out: program/obt/obt_fill.ML finds them, tools/theory_arguments.py shows and leaves them out."""
import contextlib
import io
import os
import re
import shutil
import sys
import tempfile
import unittest

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from tools import theory_arguments, theory_files  # noqa: E402
from tools.polyml import PROGRAM_DIR, run_polyml  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402
from tools.theory_check import obt_verdicts  # noqa: E402

COMMON = os.path.join(REPO, "texts", "common")
HEAD = f'use "{COMMON}/ordered_field.obt";\nSection (K : OrderedField) (x y z : (rel (ring K))) ;\nopen field_signs K ;\n'


class TestTheoryArguments(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = folder.name

    def file(self, text, name="t.obt"):
        path = os.path.join(self.folder, name)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)
        return path

    def problems(self, blocks):
        return {b["block"]: b["problem"] for b in obt_verdicts(self.file(HEAD + blocks + "\nEnd ;\n"))}

    def test_proofs_that_leave_arguments_out(self):
        found = self.problems("""
Schema in_full (p : x <= y) (q : y <= z) : x <= z := fle_trans K x y z p q ;
Schema hypotheses (p : x <= y) (q : y <= z) : x <= z := fle_trans p q ;
Schema one_hole (p : x <= y) (q : y <= z) : x <= z := fle_trans K _ y _ p q ;
Schema by_the_statement : x + y = y + x := gcomm ;
Schema by_a_neighbour (p : y <= z) : y + x <= x + z := fle_trans (fle_add x p) (fle_of_eq gcomm) ;
Schema bound_types : (Forall (p : x <= y) -> (Forall (q : y <= z) -> x <= z)) := (fn (p : _) => (fn (q : _) => (fle_trans p q))) ;
Schema in_steps : (Forall (u : F) -> (Forall (p : x <= u) -> x <= u)) := proof take u assume p have h : x <= u by fle_trans p fle_refl show x <= u by h qed ;
Schema in_calc (p : x <= y) : x + z <= z + y := calc x + z <= y + z by fle_add z p = z + y by gcomm ;""")
        self.assertEqual(found, dict.fromkeys(("in_full", "hypotheses", "one_hole", "by_the_statement", "by_a_neighbour", "bound_types",
                                               "in_steps", "in_calc")))

    def test_what_is_refused_and_why(self):
        cases = {
                # a wrong proof stays wrong
                "Schema t (p : x <= y) (q : y <= z) : z <= x := fle_trans p q ;": "",
                "Schema t (p : x <= y) (q : z <= y) : x <= z := fle_trans p q ;": "",
                "Schema t : x + y = x + z := gcomm ;": "",
                "Schema t : x = y := _ ;": "_ stands here for a whole term",
                # what nothing shows
                "Schema t (p : x <= z) : x <= z := fle_trans _ p ;": "cannot find",
                "Schema t : x <= z := fle_trans K x _ z (fle_refl K x) _ ;": "cannot find",
                "Schema t (p : x <= y) (q : y <= z) : x <= z := fle_trans x p q ;": "fle_trans has 3 argument(s) here: write (fle_trans K x y z h k) or (fle_trans h k)",
                # only proofs leave something out
                "Schema t (p : fle x y) : x <= y := p ;": "only a proof may do so",
                "Axm t : (fle _ x y) ;": "only a proof may do so",
                "abbrevFm t := (fle x y) ;": "only a proof may do so"}
        # each under a name of its own, in one file: a refused block leaves the others as they are
        found = self.problems("\n".join(block.replace(" t ", f" t{i} ", 1) for i, block in enumerate(cases)))
        for i, (block, message) in enumerate(cases.items()):
            with self.subTest(block=block):
                problem = found[f"t{i}"]
                self.assertIsNotNone(problem)
                self.assertIn(message, problem)

    def test_the_type_checker_decides(self):
        """Whatever the untrusted step gives, the statement stays and the proof is checked."""
        text = "Type Truth\nFormation Truth : type ;\nIntroduction yes : Truth ;\nElimination\nComputation\nUniqueness\nEnd ;\nType Lie\nFormation Lie : type ;\nIntroduction\nElimination\nComputation\nUniqueness\nEnd ;\nThm t : Lie := yes ;\n"
        loads = "".join(f"PolyML.use {sml_string(os.path.join(PROGRAM_DIR, 'obt', n))};\n" for n in ("obt_type_checker.ML", "obt_fill.ML", "obt_files.ML"))
        rc, out, err = run_polyml(loads + f"""
        open ObtTypeChecker;
        fun last fill = #problem (List.last (ObtFiles.check fill (ObtFiles.nothing, {sml_string(text)})));
        fun say p = print ("SAID " ^ getOpt (p, "accepted") ^ "\\n");
        val _ = say (last ObtFill.fill);
        val _ = say (last (fn _ => fn TheoremBlock (n, _, p) => TheoremBlock (n, Sym ("Truth", []), p) | b => b));
        val _ = say (last (fn _ => fn TheoremBlock (n, s, p) => AxiomBlock (n, [], s) | b => b));
        """)
        said = [line[5:] for line in out.splitlines() if line.startswith("SAID ")]
        self.assertEqual(len(said), 3, out + err)
        self.assertIn("has a type of the form Truth, expected Lie", said[0])
        self.assertEqual(said[1:], ["obt_fill.ML changed more than the proof"] * 2)

    def alone(self, path):
        """The verdict of the type checker without obt_fill.ML."""
        files = theory_files.Files()
        order = files.closure(path)
        rc, out, err = run_polyml("".join(f"PolyML.use {sml_string(os.path.join(PROGRAM_DIR, 'obt', n))};\n" for n in ("obt_type_checker.ML", "obt_files.ML")) + f"""
        val after = List.foldl (fn (text, a) => ObtFiles.useFile (a, text)) ObtFiles.nothing [{', '.join(sml_string(files.seen_by_users(p)) for p in order[:-1])}];
        val _ = List.app (fn v => print ("SAID " ^ #block v ^ " " ^ getOpt (#problem v, "accepted") ^ "\\n"))
          (ObtFiles.check (fn _ => fn b => b) (after, {sml_string(files.texts[order[-1]])}));""")
        return dict(line[5:].split(" ", 1) for line in out.splitlines() if line.startswith("SAID "))

    def test_shorten_and_complete(self):
        """What is taken out of the proofs of a text is found again, and the type checker alone accepts the completed proofs."""
        source = theory_files.content(os.path.join(COMMON, "equality.obt")).decode().replace("../../program", os.path.join(REPO, "program"))
        path = self.file(source.replace("eq_sym p", "eq_sym A x y p") + """
Schema long (A : type) (x : A) (y : A) (z : A) (e : (Id A y x)) (f : (Id A y z)) : (Id A x z) := (eq_trans A x y z (eq_sym A y x e) f) ;
Schema names (A : type) (P(x : A) : type) (x : A) (e : (P x)) (g : (Forall (h : (Id A x x)) -> (Id A x x))) : (Id A x x) :=
  (eq_trans A x x x (g (refl x)) ((fn (h : (Id A x x)) => (eq_sym A x x h)) (refl x))) ;
""")
        before, after, shorter, proofs = theory_arguments.shorten(path, True)
        self.assertLess(after, before)
        with open(path, encoding="utf-8") as f:
            short = f.read()
        self.assertIn(":= (eq_trans (eq_sym e) f) ;", short)
        statements = lambda text: re.findall(r"Schema(.*?):=", text, re.S)
        self.assertEqual(statements(short), statements(source) + statements(short)[len(statements(source)):])
        self.assertNotEqual(self.alone(path)["long"], "accepted")
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed):
            self.assertEqual(theory_arguments.complete(path), 0)
        self.assertIn("(eq_trans A x y z (eq_sym A y x e) f)", printed.getvalue())
        verdicts = self.alone(self.file(printed.getvalue(), "complete.obt"))
        self.assertEqual({v for v in verdicts.values()}, {"accepted"})
        self.assertGreaterEqual(len(verdicts), 6)


if __name__ == "__main__":
    unittest.main()
