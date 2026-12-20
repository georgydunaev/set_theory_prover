#!/usr/bin/env python3
"""PLAN 12 step 1 (#8480): program/mktd1/theories/type_conditionals.mktd1, read by
program/mktd1/theories/mktd1_reader.ML, proves the statements that program/mktd1/library/type_conditionals.ML
names, and a wrong step is refused. Loads the MKTD1 library from the heap of tools/heap_debug.sh
(saved first when it is stale, which takes minutes)."""

import os
import subprocess
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PILOT = os.path.join(ROOT, "program", "mktd1", "theories", "type_conditionals.mktd1")
NAMES = ["thm_simple_conditional_true", "thm_simple_conditional_false",
         "thm_dependent_conditional_true", "thm_dependent_conditional_false"]

SCRIPT = r'''
val () = PolyML.use "mktd1/ansii_parser.ML";
val () = PolyML.use "mktd1/theories/mktd1_reader.ML";
fun lemmas path = List.mapPartial (fn Mktd1Reader.Lemma l => SOME l | _ => NONE) (Mktd1Reader.readEntries path);
val _ = List.app (fn {name, theorem, ...} =>
    print ((if Thm.Stmt_Expression theorem = Thm.Stmt_Expression (Thm.named_theorem name) then "SAME " else "DIFFERENT ") ^ name ^ "\n"))
  (lemmas "PILOT_FILE");
val _ = (lemmas "WRONG_FILE"; print "WRONG-ACCEPTED\n") handle Mktd1Reader.Mktd1Error m => print ("WRONG-REFUSED " ^ m ^ "\n");
'''

WRONG = """theory MKTD1;
lemma wrong : forall A B. IF T THEN A ELSE B FI = B
proof take A B; show IF T THEN A ELSE B FI = B by use (if_true {T} [A, B]) top; qed;
"""


class TestMktd1Reader(unittest.TestCase):
    def test_pilot_proves_the_library_statements(self):
        subprocess.run(["bash", "tools/heap_debug.sh", "save"], cwd=ROOT, check=True,
                       capture_output=True, timeout=1800)
        with tempfile.TemporaryDirectory() as tmp:
            wrong = os.path.join(tmp, "wrong.mktd1")
            with open(wrong, "w", encoding="utf-8") as f:
                f.write(WRONG)
            script = os.path.join(tmp, "check.ML")
            with open(script, "w", encoding="utf-8") as f:
                f.write(SCRIPT.replace("PILOT_FILE", PILOT).replace("WRONG_FILE", wrong))
            res = subprocess.run(["bash", "tools/heap_debug.sh", "gen", script], cwd=ROOT,
                                 capture_output=True, text=True, timeout=600,
                                 env=dict(os.environ, OBELISK_GEN_DIR=tmp))
        out = res.stdout + res.stderr
        for name in NAMES:
            self.assertIn("SAME " + name, out, out[-3000:])
        self.assertNotIn("DIFFERENT", out, out[-3000:])
        self.assertIn("WRONG-REFUSED", out, out[-3000:])

    def test_budget(self):
        sml = os.path.join(ROOT, "program", "mktd1", "library", "type_conditionals.ML")
        self.assertLessEqual(os.path.getsize(PILOT), os.path.getsize(sml))


if __name__ == "__main__":
    unittest.main()
