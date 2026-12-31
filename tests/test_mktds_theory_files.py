#!/usr/bin/env python3
"""Accepted and refused .mktds libraries (program/mktds/mktds_theory_files.ML): the lines use, definitions, and theorems to and from Standard ML."""
import os
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools.polyml import run_polyml        # noqa: E402
from tools.sml_utils import sml_string     # noqa: E402

REFL = 'theorem {0} "x is x" : x = x\nproof\n  done = axiom refl [T := (x)];\nqed done;\n'
CITE = 'theorem {0} "" : x = x\nproof\n  done = theorem {1};\nqed done;\n'
SELF = 'theorem {0} "" : {1} = {1} proof done = axiom refl [T := ({1})]; qed done;\n'
THEORY = "theory MKTDS;\n"


def definition(text):
    return THEORY + "\n" + text


# name: (the text, None if it is accepted, else a part of the refusal). DIR stands for the folder of the files.
FILES = {
    "base.mktds": (THEORY + REFL.format("same") + 'scheme two "" : P --> P proof p = assume (P); done = impI (P) p; qed done;\n'
                   'definition Twin(A, b) "" : A = b;\n', None),
    "user.mktds": (THEORY + 'use "DIR/base.mktds";\n' + CITE.format("again", "same"), None),
    "through.mktds": (THEORY + 'use "DIR/user.mktds";\n' + CITE.format("third", "same") +
                      'theorem twins "" : (forall x. forall y. Twin(x, y) <--> x = y) proof done = definition Twin [x, y]; qed done;', None),
    "alone.mktds": (THEORY + "\n" + CITE.format("fourth", "same"), 'alone.mktds, line 5: same is given by DIR/base.mktds, which this file does not use: add  use "DIR/base.mktds";'),
    "alone_scheme.mktds": (THEORY + 'theorem f "" : x = x --> x = x proof done = scheme two [P := (x = x)]; qed done;', "two is given by DIR/base.mktds"),
    "alone_symbol.mktds": (THEORY + 'definition Other(A) "" : Twin(A, A);', "line 2: Twin is given by DIR/base.mktds"),
    "nothing.mktds": (THEORY + CITE.format("fifth", "nowhere"), "no theorem nowhere"),
    "facts.mktds": (THEORY + 'theorem f1 "" : isSet(empty_class) proof done = theorem empty_is_set; qed done;', None),
    "twice.mktds": (THEORY + 'use "DIR/base.mktds";\n' + REFL.format("same"), "line 3: same is declared before"),
    "twice_unseen.mktds": (THEORY + REFL.format("same"), "same is declared before"),
    "a_symbol.mktds": (THEORY + REFL.format("isSet"), "isSet is a symbol already"),
    "circle.mktds": (THEORY + 'use "DIR/round.mktds";\n', "round.mktds, line 2: circular use: DIR/circle.mktds uses DIR/round.mktds uses DIR/circle.mktds"),
    "round.mktds": (THEORY + 'use "DIR/circle.mktds";\n', "circular use"),
    "itself.mktds": (THEORY + 'use "DIR/itself.mktds";\n', "circular use"),
    "missing.mktds": (THEORY + '\nuse "DIR/no_such.mktds";\n', "line 3: there is no file DIR/no_such.mktds"),
    "late.mktds": (THEORY + REFL.format("late") + 'use "DIR/base.mktds";', "expected, but there is use"),
    "broken.mktds": (THEORY + "theorem", "broken.mktds, line 2: "),
    "user_of_broken.mktds": (THEORY + 'use "DIR/broken.mktds";', "DIR/broken.mktds, line 2: "),
    # ---- Standard ML ----
    "gives.ML": ('val () = MKTDSTheoryFiles.give ("from_sml", MKTDSTheoryFiles.theorem "empty_is_set");', None),
    "takes.mktds": (THEORY + 'use "DIR/gives.ML";\ntheorem t1 "" : isSet(empty_class) proof done = theorem from_sml; qed done;', None),
    "takes_not.mktds": (THEORY + 'theorem t2 "" : isSet(empty_class) proof done = theorem from_sml; qed done;', "from_sml is given by DIR/gives.ML"),
    # ---- definitions ----
    "def_term.mktds": (definition('definition others(A) "" : {x | x notin A};\ndefinition nothing_new "" : empty_class;\n' + SELF.format("t3", "others(nothing_new)")), None),
    "def_free.mktds": (definition('definition D1(A) "" : x in A;'), "line 3: D1: x is neither an argument nor bound"),
    "def_no_argument.mktds": (definition('definition D2(A) "" : A in B;'), "line 3: D2: B is no argument"),
    "def_formula.mktds": (definition('definition D3(A) "" : ~ A;'), "D3: the argument A stands for a term, not for a formula"),
    "def_bound.mktds": (definition('definition D4(a) "" : forall a. a = a;'), "D4: the argument a is bound in the body"),
    "def_twice.mktds": (definition('definition D5(a, a) "" : a = a;'), "D5: not a definition"),
    "def_itself.mktds": (definition('definition D6(a) "" : D6(a);'), "line 3: "),
    "def_known.mktds": (definition('definition isSet(a) "" : a = a;'), "isSet is a symbol already"),
    "def_substitution.mktds": (definition('definition D7(A) "" : A[A/x] = A;'), "D7: a definition has no substitution"),
    "def_symbol.mktds": (definition('definition D8(isSet) "" : isSet = isSet;'), "isSet is a symbol, not an argument"),
    "def_rest.mktds": (definition('definition D9(a) "" : {x | x in a} a;'), "=, !=, in or notin expected, but there is a"),
    "def_theorem.mktds": (THEORY + 'use "DIR/base.mktds";\ndefinition same "" : empty_class;', "same is declared before"),
}

SML = """
use "shared/libs/000_use_all_libs.ML";
val use = Libraries.load;
use "mktds/mktds_theory_files.ML";
fun attempt file = (Libraries.load file; print ("\\n@@" ^ file ^ "@accepted\\n")) handle MKTDSLanguage.MKTDS m => print ("\\n@@" ^ file ^ "@" ^ m ^ "\\n");
"""
AFTER = r"""
local open MKTDSLanguage in
  val th = MKTDSTheoryFiles.theorem "again"
  val () = if MKTDSPedestal.concl th = eq (Var (V "x")) (Var (V "x")) then print "\n@@the theorem\n" else ()
  val () = if MKTDSPedestal.is_theorem (MKTDSTheoryFiles.scheme "two") then () else print "\n@@the scheme\n"
  val () = ignore (MKTDSTheoryFiles.theorem "nowhere") handle MKTDS m => print ("\n@@" ^ m ^ "\n")
  val () = MKTDSTheoryFiles.give ("again", th) handle MKTDS m => print ("\n@@" ^ m ^ "\n")
  val () = MKTDSTheoryFiles.give ("open", MKTDSPedestal.assume (bot ())) handle MKTDS m => print ("\n@@" ^ m ^ "\n")
end;
"""


class TestTheoryFiles(unittest.TestCase):
    def test_accepted_and_refused_libraries(self):
        with tempfile.TemporaryDirectory() as folder:
            for name, (text, _) in FILES.items():
                (Path(folder) / name).write_text(text.replace("DIR", folder), encoding="utf-8")
            Path(folder, "sml_user.ML").write_text('val _ = MKTDSTheoryFiles.theorem "same";', encoding="utf-8")
            code = (f'OS.FileSys.chDir {sml_string(str(ROOT / "program"))};\n' + SML +
                    "".join(f"val () = attempt {sml_string(os.path.join(folder, name))};\n" for name in FILES) + AFTER +
                    f'val () = Libraries.load {sml_string(os.path.join(folder, "sml_user.ML"))} handle e => print ("\\n@@SML: refused\\n");\n')
            exit_code, out, err = run_polyml(code, timeout=300)
            out = (out + err).replace(folder, "DIR")
        self.assertEqual(exit_code, 0, out[-3000:])
        said = dict(line[2:].split("@", 1) for line in out.splitlines() if line.startswith("@@DIR/"))
        for name, (_, refusal) in FILES.items():
            with self.subTest(name):
                if refusal is None:
                    self.assertEqual(said.get(f"DIR/{name}"), "accepted")
                else:
                    self.assertIn(refusal, said.get(f"DIR/{name}", "no answer"))
        for line in ("@@the theorem", "@@the scheme", "@@no loaded library gives the theorem nowhere", "@@again is given twice", "@@not a theorem: open"):
            self.assertIn(line + "\n", out)
        self.assertRegex(out, r"DIR/sml_user.ML: same is given by DIR/base.mktds, which it does not use")


if __name__ == "__main__":
    unittest.main()
