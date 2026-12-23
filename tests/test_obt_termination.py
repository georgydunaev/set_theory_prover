#!/usr/bin/env python3
"""The termination checker of theory files (program/obt/obt_termination.ML, ./obelisk termination)."""

import json
import os
import subprocess
import sys
import tempfile
import unittest

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

TYPES = """
Type Nat Formation Nat : type ; Introduction 0 : Nat ; (n : Nat) |- (succ n) : Nat ; End ;
Type False Formation False : type ; End ;
Type List (A : type) Formation (List A) : type ;
  Introduction (nil A) : (List A) ; (h : A) (t : (List A)) |- (cons A h t) : (List A) ; End ;
"""
D = """
Type D Formation D : type ; Introduction (f(x : D) : False) |- (lam (x. (f x))) : D ; End ;
Const use (d : D) (e : D) |- (use d e) : False ; Computation
  (f(x : D) : False) (e : D) |- (use (lam (x. (f x))) e) =COMP= (f e) : False ; End ;
"""
PLUS = """Const plus (m : Nat) (n : Nat) |- (plus m n) : Nat ; Computation (n : Nat) |- (plus 0 n) =COMP= n : Nat ;
  (m : Nat) (n : Nat) |- (plus (succ m) n) =COMP= (succ (plus m n)) : Nat ; End ;
"""
# the blocks, and for each function the answer; for `not known` words of the reason
CASES = {
    "structural": (PLUS, {"plus": "terminates"}),
    "calls_itself": ("Const bad (n : Nat) |- (bad n) : False ; Computation (n : Nat) |- (bad n) =COMP= (bad n) : False ; End ;",
                     {"bad": "calls itself"}),
    "larger_argument": ("Const up (n : Nat) |- (up n) : Nat ; Computation (n : Nat) |- (up (succ n)) =COMP= (up (succ (succ n))) : Nat ; End ;",
                        {"up": "calls itself"}),
    # Ackermann: the first argument gets smaller, or it stays and the second does; and the inner call is an argument
    "lexicographic": ("Const ack (m : Nat) (n : Nat) |- (ack m n) : Nat ; Computation (n : Nat) |- (ack 0 n) =COMP= (succ n) : Nat ; "
                      "(m : Nat) |- (ack (succ m) 0) =COMP= (ack m (succ 0)) : Nat ; "
                      "(m : Nat) (n : Nat) |- (ack (succ m) (succ n)) =COMP= (ack m (ack (succ m) n)) : Nat ; End ;", {"ack": "terminates"}),
    # every call makes one argument smaller and the other one larger
    "exchange": ("Const swing (m : Nat) (n : Nat) |- (swing m n) : Nat ; Computation "
                 "(m : Nat) (n : Nat) |- (swing (succ m) n) =COMP= (swing m (succ n)) : Nat ; "
                 "(n : Nat) |- (swing 0 (succ n)) =COMP= (swing (succ n) 0) : Nat ; End ;", {"swing": "calls itself"}),
    "mutual": ("Const even (n : Nat) |- (even n) : Nat ; and odd (n : Nat) |- (odd n) : Nat ; Computation "
               "(even 0) =COMP= (succ 0) : Nat ; (n : Nat) |- (even (succ n)) =COMP= (odd n) : Nat ; "
               "(odd 0) =COMP= 0 : Nat ; (n : Nat) |- (odd (succ n)) =COMP= (even n) : Nat ; End ;", {"even": "terminates", "odd": "terminates"}),
    "mutual_without_end": ("Const a (n : Nat) |- (a n) : Nat ; and b (n : Nat) |- (b n) : Nat ; Computation "
                           "(n : Nat) |- (a (succ n)) =COMP= (b n) : Nat ; (n : Nat) |- (b n) =COMP= (a (succ n)) : Nat ; End ;",
                           {"a": "calls itself", "b": "calls itself"}),
    # a function as an argument is finished by assumption; a recursive call inside a function that is passed on counts as a call
    "map": ("Const map (f(x : Nat) : Nat) (l : (List Nat)) |- (map (x. (f x)) l) : (List Nat) ; Computation "
            "(f(x : Nat) : Nat) |- (map (x. (f x)) (nil Nat)) =COMP= (nil Nat) : (List Nat) ; "
            "(f(x : Nat) : Nat) (h : Nat) (t : (List Nat)) |- (map (x. (f x)) (cons Nat h t)) =COMP= (cons Nat (f h) (map (x. (f x)) t)) : (List Nat) ; End ;",
            {"map": "terminates"}),
    "call_inside_a_function": ("Const apply (f(x : Nat) : Nat) (n : Nat) |- (apply (x. (f x)) n) : Nat ; Computation "
                               "(f(x : Nat) : Nat) (n : Nat) |- (apply (x. (f x)) n) =COMP= (f n) : Nat ; End ; "
                               "Const hide (n : Nat) |- (hide n) : Nat ; Computation (n : Nat) |- (hide n) =COMP= (apply (x. (hide x)) n) : Nat ; End ; "
                               "Const passing (n : Nat) |- (passing n) : Nat ; Computation (passing 0) =COMP= 0 : Nat ; "
                               "(n : Nat) |- (passing (succ n)) =COMP= (apply (x. (passing n)) n) : Nat ; End ;",
                               {"apply": "terminates", "hide": "calls itself", "passing": "terminates"}),
    # [WHY] no function calls itself here, and (use w w) computes for ever
    "function_in_data": (D + "abbrevTerm w : D := (lam (x. (use x x))) ; Thm absurd : False := (use w w) ; "
                         "Const through (n : Nat) |- (through n) : False ; Computation (n : Nat) |- (through n) =COMP= (use w w) : False ; End ;",
                         {"use": "kept in data", "through": "it uses use"}),
    "function_in_data_passed_on": (D + "Const call (f(x : D) : False) (e : D) |- (call (x. (f x)) e) : False ; Computation "
                                   "(f(x : D) : False) (e : D) |- (call (x. (f x)) e) =COMP= (f e) : False ; End ; "
                                   "Const round (d : D) (e : D) |- (round d e) : False ; Computation "
                                   "(f(x : D) : False) (e : D) |- (round (lam (x. (f x))) e) =COMP= (call (x. (f x)) e) : False ; End ;",
                                   {"use": "kept in data", "call": "terminates", "round": "kept in data"}),
    # keep ignores its argument, so (keep (bad 0)) is finished and bad 0 is not
    "computation_in_a_left_side": ("Const bad (n : Nat) |- (bad n) : Nat ; Computation (n : Nat) |- (bad n) =COMP= (bad n) : Nat ; End ; "
                                   "Const keep (n : Nat) |- (keep n) : Nat ; Computation (keep 0) =COMP= 0 : Nat ; End ; "
                                   "Const open (n : Nat) |- (open n) : Nat ; Computation (n : Nat) |- (open (keep n)) =COMP= n : Nat ; End ;",
                                   {"bad": "calls itself", "keep": "terminates", "open": "looks at the function keep"}),
    "assumed": ("Const c (n : Nat) |- (c n) : False ; End ;", {"c": "assumed"}),
    "uses_another": ("Const bad (n : Nat) |- (bad n) : Nat ; Computation (n : Nat) |- (bad n) =COMP= (bad n) : Nat ; End ; "
                     "abbrevTerm hidden : Nat := (bad 0) ; Const g (n : Nat) |- (g n) : Nat ; Computation (n : Nat) |- (g n) =COMP= hidden : Nat ; End ;",
                     {"bad": "calls itself", "g": "it uses hidden"}),
}


def termination(path):
    proc = subprocess.run([sys.executable, os.path.join(REPO_DIR, "tools", "file_commands.py"), "termination", path, "--json"],
                          text=True, capture_output=True, timeout=110)
    return proc.returncode, json.loads(proc.stdout)["functions"] if proc.returncode == 0 else proc.stderr


class TestTermination(unittest.TestCase):
    def test_cases(self):
        """[WHY] All cases in one file, each name with the name of its case, so that Poly/ML starts once."""
        import re
        text, expected = TYPES, {}
        for case, (blocks, answers) in CASES.items():
            names = set(re.findall(r"(?:Const|and|Type|abbrevTerm|Thm) ([a-zA-Z]+)", blocks)) | ({"lam"} if "lam" in blocks else set())
            text += "\n" + re.sub(r"[A-Za-z_]+", lambda m: f"{m[0]}_{case}" if m[0] in names else m[0], blocks)
            for name, words in answers.items():
                expected[f"{name}_{case}"] = re.sub(r"\b(use|hidden|keep)$", lambda m: f"{m[1]}_{case}", words)
        with tempfile.TemporaryDirectory() as work:
            path = os.path.join(work, "t.obt")
            with open(path, "w", encoding="ascii") as f:
                f.write(text)
            rc, found = termination(path)
        self.assertEqual(rc, 0, found)
        found = {a["function"]: a for a in found}
        self.assertEqual(set(found), set(expected))
        for name, words in expected.items():
            with self.subTest(name):
                if words in ("terminates", "assumed"):
                    self.assertEqual(found[name]["answer"], words, found[name])
                else:
                    self.assertEqual(found[name]["answer"], "not known")
                    self.assertIn(words, found[name]["reason"])
        self.assertIn("no computation rule fits", found["up_larger_argument"]["missing_case"])

    def test_a_rejected_file_has_no_answer(self):
        with tempfile.TemporaryDirectory() as work:
            path = os.path.join(work, "t.obt")
            with open(path, "w", encoding="ascii") as f:
                f.write(TYPES + "Thm t : False := 0 ;")
            rc, message = termination(path)
        self.assertEqual(rc, 1)
        self.assertIn("rejects 1 block", message)

    def test_functions_kept_in_data_are_not_known_in_antt(self):
        rc, found = termination(os.path.join(REPO_DIR, "program", "obt", "antt.obt"))
        answers = [(a["function"], a["answer"]) for a in found]
        self.assertEqual(rc, 0)
        self.assertEqual(len(answers), len(set(answers)))
        self.assertIn(("coe", "not known"), answers)
        self.assertIn(("ind_Nat", "terminates"), answers)


if __name__ == "__main__":
    unittest.main()
