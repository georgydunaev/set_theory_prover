#!/usr/bin/env python3
"""Stages 1 and 2 of docs/want/SELF_HOSTING_PLAN.md: the type checker written as a theory file
(program/obt/obt_type_checker.obt), extracted as a program, gives the verdicts of obt_type_checker.ML on every
.obt file of whole_files, its own file too, and on theories with faults. Both count the same steps."""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test_obt_type_checker_obt import BASE, CHECK_ERRORS, OBT_DIR, REPO_DIR, STAGE1, TEXTS, run, whole_files

HELPERS = TEXTS[TEXTS.index("(* names of the reader"):TEXTS.index("fun token (C")]
OWN = os.path.join(OBT_DIR, "obt_type_checker.obt")
TYPES = os.path.join(REPO_DIR, "program", "mktd3", "theories", "mktd3_types.obt")

# Steps of the last block of each text, after the rules of MKTD3, by both type checkers.
STEPS = r"""
val pairT = now (C ("Prod", [nameT, ty "Tm"]));
fun premiseV ({ name = n, params, ty = a } : T.Premise) = C ("premise", [now (name n), now (typedV params), now (tm a)])
and typedV l = list pairT (List.map (fn (x, a) => C ("pair", [nameT, ty "Tm", now (name x), now (tm a)])) l);
fun optionV NONE = C ("none", [ty "Tm"]) | optionV (SOME t) = C ("some", [ty "Tm", now (tm t)]);
fun premisesV ps = now (list (ty "Premise") (List.map premiseV ps));
fun ruleV ({ premises, subject, other, ty = a } : T.Rule) =
  C ("rule", [premisesV premises, now (tm subject), now (optionV other), now (tm a)]);
fun rulesV rs = now (list (ty "Rule") (List.map ruleV rs));
fun indexV T.NoRules = now (C ("noRules", []))
  | indexV (T.Red node) = nodeV node
  | indexV (T.Black node) = nodeV node
and nodeV (l, g, rs, r) = now (C ("rulesAt", [indexV l, now (name g), rulesV rs, indexV r]));
(* the statement a of the theorem f is the rule f : a in an index *)
fun theoremsV theorems =
  indexV (List.foldl (fn ((f, a), d) => T.indexed d { premises = [], subject = T.Sym (f, []), other = NONE, ty = a }) T.NoRules theorems);
fun theoryV ({ sorts, inclusions, theorems, typingsOf, equationsOf, ... } : T.Theory) =
  now (C ("theory", [rulesV sorts, rulesV inclusions, indexV typingsOf, indexV equationsOf, theoremsV theorems]));
val start = now (C ("st", [now (N 0), now (N 100000), now (C ("nil", [ty "Inferred"]))]));
fun ending word = now (L (2, fn [_, s] => C (word, [s]) | _ => raise Fail "ending"));
fun counted (C (word, [s])) =
      (case force s of C ("st", [_, n, _]) => (word, (case force n of N k => 100000 - IntInf.toInt k | v => raise Fail (show v))) | v => raise Fail (show v))
  | counted v = raise Fail (show v);
fun declared th b =
  let val ends = [start, ending "accepted", ending "rejected"]
  in
    counted (case b of
      T.TheoremBlock (n, st, pf) => Self.s_declareStatement ([now (name n), now (tm st), now (optionV (SOME pf)), th] @ ends)
    | T.SchemaBlock (n, ps, st, pf) => Self.s_declareSchema ([now (name n), premisesV ps, now (tm st), now (optionV (SOME pf)), th] @ ends)
    | T.AbbrevBlock (w, n, ps, a, body) =>
        Self.s_declareAbbrev ([now (name w), now (name n), premisesV ps, now (optionV a), now (tm body), th] @ ends)
    | _ => raise Fail "a block without steps of its own")
  end;
val rules = #1 (T.checkFrom T.empty (T.read (let val f = TextIO.openIn "TYPES" in TextIO.inputAll f before TextIO.closeIn f end)));
fun steps text =
  let
    val blocks = T.read text
    val b = List.last blocks
    val (th, _) = T.checkFrom rules (List.take (blocks, length blocks - 1))
    val (_, verdicts) = T.checkFrom th [b]
    val theirs = (if List.all (not o isSome o #problem) verdicts then "accepted" else "rejected", !T.steps)
    val ours = declared (theoryV th) b
    fun shown (w, n) = w ^ " " ^ Int.toString n
  in print ((if ours = theirs then "SAME " else "DIFFER " ^ shown ours ^ " ") ^ shown theirs ^ "\n") end;
val _ = List.app steps [TEXTS];
"""


def nested_projection(depth, step="snd", at="p"):
    """a projection out of nested Sigma types, `depth` levels deep"""
    a, t = "Nat", at
    for _ in range(depth):
        a, t = f"(Sigma (x : Nat) * {a})", f"({step} {t})"
    return f"Schema a (p : {a}) : Nat := {t} ;"


def nested_application(depth):
    """a function of two arguments, applied inside its own argument"""
    t = "x"
    for _ in range(depth):
        t = f"((f {t}) x)"
    return f"Schema a (f : (Pi (x : Nat) -> (Pi (y : Nat) -> Nat))) (x : Nat) : (Id Nat {t} {t}) := (refl {t}) ;"


STEP_TEXTS = (
    [nested_projection(d) for d in range(1, 9)] + [nested_application(d) for d in range(1, 7)] +
    [nested_projection(8, at="0"), nested_projection(3, step="fst"),
     "abbrevTerm two : Nat := (succ (succ 0)) ; Thm a : (Id Nat two (succ (succ 0))) := (refl two) ;",
     "abbrevTerm two (f : (Pi (x : Nat) -> Nat)) : Nat := (f (f (f 0))) ;",
     "abbrevFm same (x : Nat) := (Id Nat x x) ;",
     "Thm a : (SmallType 1) := (Pi (x : Nat) -> (Sigma (y : Nat) * Nat)) ;",
     "abbrevType Two := (Sigma (x : Nat) * Nat) ; Thm a : (LargeType 0) := Two ;"])


class TestObtTypeCheckerVerdicts(unittest.TestCase):
    def same(self, files):
        out = run(HELPERS + STAGE1.replace("FILES", ", ".join('"%s"' % f for f in files)).replace("[TEXTS]", "[]"))
        self.assertEqual(out.count("SAME"), len(files), out)
        self.assertNotIn("DIFFER", out, out)

    def test_own_file(self):
        self.same([OWN])

    def test_files(self):
        files = [f for f in whole_files() if os.path.basename(f) != os.path.basename(OWN)]
        self.same(files)

    def test_faults(self):
        texts = ", ".join('("fault %d", "%s")' % (i, (BASE + e).replace('\\', '\\\\').replace('"', '\\"')) for i, e in enumerate(CHECK_ERRORS))
        out = run(HELPERS + STAGE1.replace("FILES", "").replace("[TEXTS]", "[" + texts + "]"))
        self.assertEqual(out.count("SAME"), len(CHECK_ERRORS), out)
        self.assertNotIn("DIFFER", out, out)

    def steps(self, texts):
        """the lines of STEPS on these texts"""
        out = run(HELPERS + STEPS.replace("TYPES", TYPES).replace("[TEXTS]", "[" + ", ".join(f'"{t}"' for t in texts) + "]"))
        self.assertEqual(out.count("SAME"), len(texts), out)
        return [line.split()[1:] for line in out.splitlines() if line.startswith("SAME")]

    def test_steps(self):
        found = self.steps(STEP_TEXTS)
        depths = {"projection": found[:8], "application": found[8:14]}
        for what, rows in depths.items():
            counts = [int(n) for _, n in rows]
            self.assertEqual({w for w, _ in rows}, {"accepted"}, what)
            # [WHY] Nested arguments cost a polynomial number of steps: doubling would show from depth 4 on.
            for before, after in zip(counts[3:], counts[4:]):
                self.assertLess(after, 1.8 * before, f"{what}: {counts}")


if __name__ == "__main__":
    unittest.main()
