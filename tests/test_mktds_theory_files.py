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
CODED = THEORY + 'use "mktds/mktds_coded_reasons.ML";\n'


def block(statement, proof):
    """A file whose only theorem has the statement and a proof in blocks."""
    name = "t" + str(abs(hash((statement, proof))))
    return THEORY + f'theorem {name} "" : {statement} proof {proof} qed;'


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
    # ---- proofs in blocks ----
    "blocks.mktds": (THEORY + """
definition Below(a, b) "" : forall x in a. x in b;
theorem b1 "" : forall a. forall b. forall c. Below(a, b) /\\ Below(b, c) --> Below(a, c)
proof fix a, b, c; assume h : Below(a, b) /\\ Below(b, c); unfold Below; fix x with x_in; show by h, x_in opening Below; qed;
theorem b2 "" : forall a. forall b. Below(a, b) /\\ Below(b, a) --> a = b
proof fix a, b; assume h; have ab : forall x. x in a <--> x in b by h opening Below; show by extensionality[a, b], ab; qed;
theorem b3 "" : forall a. forall b. forall c. a = b /\\ b = c --> singleton(a) = singleton(c)
proof fix a, b, c; assume h; let s := singleton(b); calc all : singleton(a) = s by h = singleton(c) by h;
  cases (a in b); case yes : a in b by all; case no : a notin b proof show by all; qed; qed;
theorem b4 "" : forall a. (exists x in a. x = x) --> ~ a = empty_class
proof fix a; assume some; assume empty : a = empty_class; obtain x, y with x_in : x in a, same : y = x by some; show by empty, x_in opening empty_class; qed;
theorem b5 "" : forall a. forall b. forall c. a = b \\/ a = c --> a in upair(b, c) \\/ ~ isSet(a)
proof fix a, b, c; assume h; cases h; case l : a = b by l opening upair; case r : a = c by r opening upair; qed;
theorem b6 "" : forall a. ~ ~ a = a proof fix a; suppose no : ~ ~ ~ a = a; show by no; qed;
theorem b7 "" : forall x set. forall a. (x in a --> Bot) --> (x in a <--> Bot) proof fix x with s, a; assume h; show by h; qed;
theorem b8 "" : forall a. exists x. x in a --> (forall y. y in a) proof show by; qed;
theorem b9 "" : forall a. forall b set. Below(a, b) --> (forall x in a. isSet(x)) proof fix a, b; assume h; show by b1[a, _, b], h opening Below; qed;
scheme s1 "" : (exists x. P /\\ Q) --> (exists x. Q /\\ P)
proof assume h; obtain x with p : P, q : Q by h; show by p, q; qed;
scheme s2 "" : (exists x. P /\\ Q) <--> (exists x. Q /\\ P)
proof show by scheme s1 [P := (P), Q := (Q)], scheme s1 [P := (Q), Q := (P)]; qed;
scheme s3 "" : (forall x. P --> Q) --> (forall x. P) --> (forall x. Q) proof assume h; assume all; fix x; show by h, all; qed;
""", None),
    # what is false or not said must be refused, whatever the search does
    "wrong_swap.mktds": (block("(forall x. exists y. x in y) --> (exists y. forall x. x in y)", "show by;"), "does not follow"),
    "wrong_converse.mktds": (block("forall a. forall b. Subclass(a, b) --> Subclass(b, a)", "fix a, b; assume h; show by h opening Subclass;"), "open case: x' ∈ b"),
    "wrong_falsity.mktds": (block("Bot", "show by empty_is_set, pair_is_set, pair_injective, extensionality, regularity, set_exists;"), "line 2: show: "),
    "wrong_obtain.mktds": (block("forall a. (exists x. x in a) --> (forall x. x in a)", "fix a; assume h; fix x; obtain x with p : x in a by h; show by p;"), "the name x is used already"),
    "wrong_generalisation.mktds": (block("forall x. forall a. x in a --> (forall x. x in a)", "fix x, a; assume h; fix x; show by h;"), "the name x is used already"),
    "wrong_capture.mktds": (block("forall a. exists y. forall x. x in y <--> x in a", "fix a; have h : forall z. exists y. z in y by; show by h[a];"), "does not follow"),
    "wrong_scheme.mktds": (THEORY + 'scheme w1 "" : P --> (forall x. P) proof assume h; fix x; show by h; qed;', "x is not free in P"),
    "wrong_scheme2.mktds": (THEORY + 'scheme w2 "" : (exists x. P) /\\ (exists x. Q) --> (exists x. P /\\ Q) proof assume h; show by h; qed;', "does not follow"),
    "wrong_premise.mktds": (block("isSet(x) --> x = x", "assume h : isSet(y); show by;"), "line 2: the premise is isSet(x)"),
    "wrong_last.mktds": (block("isSet(x) --> x = x", "assume h; qed h; theorem u : Bot proof"), "to prove is x = x"),
    "wrong_case.mktds": (block("a = b \\/ a = c --> a = b", "assume h; cases h; case l : a = b by l; case r : a = c by r;"), "does not follow"),
    "wrong_label.mktds": (block("isSet(x) --> isSet(y) --> x = x", "assume h; assume h; show by;"), "two steps h"),
    # ---- steps inside a coded theory ----
    "coded.mktds": (CODED + """theorem chained "" :
  forall d. forall a set. forall b set. forall c set. isTheory(d) /\\ Proves(d, code_imp(a, b)) /\\ Proves(d, code_imp(b, c)) --> Proves(d, code_imp(a, c))
proof
  fix d, a with a_set, b with b_set, c with c_set;
  assume h;
  show derived by h, a_set, b_set, c_set;
qed;
theorem turned "" :
  forall d. forall a set. forall b set. isTheory(d) --> (Proves(d, code_imp(a, b)) <--> Proves(d, code_imp(code_neg(b), code_neg(a))))
proof
  fix d, a with a_set, b with b_set;
  assume t;
  have there : Proves(d, code_imp(a, b)) --> Proves(d, code_imp(code_neg(b), code_neg(a)))
  proof assume h; show derived by t, h, a_set, b_set; qed;
  have back : Proves(d, code_imp(code_neg(b), code_neg(a))) --> Proves(d, code_imp(a, b))
  proof assume h; show derived by t, h, a_set, b_set; qed;
  show by there, back;
qed;
theorem peirce "" : forall d. forall a set. forall b set. isTheory(d) --> Proves(d, code_imp(code_imp(code_imp(a, b), a), a))
proof
  fix d, a with a_set, b with b_set; assume t; show derived by t, a_set, b_set;
qed;
theorem inconsistent "" : forall d. isTheory(d) /\\ (exists a. Proves(d, a) /\\ Proves(d, code_neg(a))) --> ~ isConsistent(d)
proof
  fix d; assume h;
  obtain a with a1 : Proves(d, a), a2 : Proves(d, code_neg(a)) by h;
  have no : Proves(d, code_bot) derived by h, a1, a2;
  show by no opening isConsistent;
qed;
theorem cases_in "" : forall d. forall a set. forall b set. isTheory(d) /\\ Proves(d, code_imp(a, b)) /\\ Proves(d, code_imp(code_neg(a), b)) --> b in {x | Proves(d, x)}
proof
  fix d, a with a_set, b with b_set; assume h;
  have r : Proves(d, b) derived by h, a_set, b_set;
  show by r, b_set;
qed;
""", None),
    # the theorem of Loeb, as a longer example; mktds_selector_proofs.ML proves it in Standard ML
    "coded_loeb.mktds": (CODED + 'use "mktds/mktds_selector_proofs.ML";\n' + """theorem loeb_example "what d proves from its own provability, d proves" :
  forall b. forall d. forall a set. isTheory(d) /\\ isProvabilityOperator(b, d) /\\ hasFixedPoints(b, d) --> Proves(d, code_imp(value(b, a), a)) --> Proves(d, a)
proof
  fix b, d, a with a_set;
  assume h : isTheory(d) /\\ isProvabilityOperator(b, d) /\\ hasFixedPoints(b, d);
  assume reflects;
  # the laws of the operator, by its definition
  have formulas : forall c set. isSet(value(b, c)) by h opening isProvabilityOperator;
  have necessary : forall c set. Proves(d, c) --> Proves(d, value(b, c)) by h opening isProvabilityOperator;
  have distributes : forall c set. forall e set. Proves(d, code_imp(value(b, code_imp(c, e)), code_imp(value(b, c), value(b, e)))) by h opening isProvabilityOperator;
  have repeats : forall c set. Proves(d, code_imp(value(b, c), value(b, value(b, c)))) by h opening isProvabilityOperator;
  obtain g with g_set : isSet(g), opens : Proves(d, code_imp(g, code_imp(value(b, g), a))), closes : Proves(d, code_imp(code_imp(value(b, g), a), g))
    by h, a_set opening hasFixedPoints;
  let box_g := value(b, g);
  have in_box : Proves(d, value(b, code_imp(g, code_imp(box_g, a)))) by necessary, opens, proves_is_set;
  have g_gives_a : Proves(d, code_imp(box_g, a))
    derived by h, reflects, in_box, distributes[g, code_imp(box_g, a)], distributes[box_g, a], repeats[g], formulas, a_set, g_set;
  have g_holds : Proves(d, g) derived by h, closes, g_gives_a, formulas, a_set, g_set;
  have box_g_holds : Proves(d, box_g) by necessary, g_holds, g_set;
  show derived by h, g_gives_a, box_g_holds, formulas, a_set, g_set;
qed;
""", None),
    "coded_converse.mktds": (CODED + 'theorem c1 "" : forall d. forall a set. forall b set. isTheory(d) /\\ Proves(d, code_imp(a, b)) --> Proves(d, code_imp(b, a)) '
                             'proof fix d, a with a_set, b with b_set; assume h; show derived by h, a_set, b_set; qed;', "code_imp(b, a) is no consequence"),
    "coded_other.mktds": (CODED + 'theorem c2 "" : forall d. forall e. forall a. isTheory(d) /\\ Proves(e, a) --> Proves(d, a) '
                          'proof fix d, e, a; assume h; show derived by h; qed;', "a is no consequence"),
    "coded_theory.mktds": (CODED + 'theorem c3 "" : forall d. forall a set. Proves(d, code_imp(a, a)) proof fix d, a with s; show derived by s; qed;', "a fact is missing: isTheory(d)"),
    "coded_set.mktds": (CODED + 'theorem c4 "" : forall d. forall a. isTheory(d) --> Proves(d, code_imp(a, a)) proof fix d, a; assume h; show derived by h; qed;', "a fact is missing: isSet(a)"),
    "coded_unseen.mktds": (block("x = x", "show derived by;"), "derived is given by mktds/mktds_coded_reasons.ML"),
    "no_reason.mktds": (block("x = x", "have h : x = x guessed by;"), "no reason guessed by"),
    "inner_name.mktds": (block("x = x", "have h : x = x proof have k : x = x by; show by k; qed; show by k;"), "no step, theorem or axiom without metavariables k"),
    "not_finished.mktds": (block("isSet(x) --> x = x", "assume h;"), "a name expected, but there is ;"),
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
