#!/usr/bin/env python3
"""PLAN 12 (#8480): each program/mktd1/theories/*.mktd1 file, read by
program/mktd1/theories/mktd1_reader.ML, proves exactly the statements that the SML library file it
translates (program/mktd1/library/<same stem>.ML) names, within the size budget; a wrong step is
refused. Loads the MKTD1 library, which reads the .mktd1 files (mktd1/library/foundations.ML), from
the heap of tools/heap_debug.sh (saved first when it is stale, which takes minutes); then each SML
file is loaded on top: Thm.name_theorem refuses a name that already names another statement."""

import os
import re
import subprocess
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
THEORIES = os.path.join(ROOT, "program", "mktd1", "theories")
LIBRARY = os.path.join(ROOT, "program", "mktd1", "library")
FILES = sorted(f for f in os.listdir(THEORIES) if f.endswith(".mktd1"))

SCRIPT = r'''
fun lemmas path = List.mapPartial (fn Mktd1Reader.Lemma l => SOME l | _ => NONE) (Mktd1Reader.readEntries path);
fun check path = (List.app (fn {name, theorem, ...} =>
    print ((if Thm.Stmt_Expression theorem = Thm.Stmt_Expression (Thm.named_theorem name) then "SAME " else "DIFFERENT ") ^ name ^ "\n"))
  (lemmas path)) handle Mktd1Reader.Mktd1Error m => print ("REFUSED " ^ m ^ "\n");
val _ = List.app check [PATHS];
fun sml path = (PolyML.use path; print ("SML-SAME " ^ path ^ "\n"))
  handle e => print ("DIFFERENT " ^ path ^ ": " ^ exnMessage e ^ "\n");
val _ = List.app sml [SML_PATHS];
val _ = (lemmas "WRONG_FILE"; print "WRONG-ACCEPTED\n") handle Mktd1Reader.Mktd1Error m => print ("WRONG-REFUSED " ^ m ^ "\n");
'''

WRONG = """theory MKTD1;
lemma wrong : forall A B. IF T THEN A ELSE B FI = B
proof take A B; show IF T THEN A ELSE B FI = B by use (if_true {T} [A, B]) top; qed;
"""


def lemma_names(path):
    with open(path, encoding="utf-8") as f:
        return re.findall(r"^lemma\s+([A-Za-z0-9_']+)\s*:", f.read(), re.M)


def sml_names(path):
    """The names under which the SML file enters theorems: DefGen.verify "x" and Thm.name_theorem "x"."""
    with open(path, encoding="utf-8") as f:
        return re.findall(r'(?:DefGen\.verify|name_theorem)\s+"([A-Za-z0-9_\']+)"', f.read())


class TestMktd1Reader(unittest.TestCase):
    def test_files_prove_the_library_statements(self):
        subprocess.run(["bash", "tools/heap_debug.sh", "save"], cwd=ROOT, check=True,
                       capture_output=True, timeout=1800)
        with tempfile.TemporaryDirectory() as tmp:
            wrong = os.path.join(tmp, "wrong.mktd1")
            with open(wrong, "w", encoding="utf-8") as f:
                f.write(WRONG)
            paths = ", ".join('"mktd1/theories/%s"' % f for f in FILES)
            sml_paths = ", ".join('"mktd1/library/%s.ML"' % f[: -len(".mktd1")] for f in FILES)
            script = os.path.join(tmp, "check.ML")
            with open(script, "w", encoding="utf-8") as f:
                f.write(SCRIPT.replace("SML_PATHS", sml_paths).replace("PATHS", paths).replace("WRONG_FILE", wrong))
            res = subprocess.run(["bash", "tools/heap_debug.sh", "gen", script], cwd=ROOT,
                                 capture_output=True, text=True, timeout=900,
                                 env=dict(os.environ, OBELISK_GEN_DIR=tmp))
        out = res.stdout + res.stderr
        for name in FILES:
            for lemma in lemma_names(os.path.join(THEORIES, name)):
                self.assertIn("SAME " + lemma + "\n", out, out[-3000:])
        for name in FILES:
            self.assertIn("SML-SAME mktd1/library/%s.ML\n" % name[: -len(".mktd1")], out, out[-3000:])
        self.assertNotIn("DIFFERENT", out, out[-3000:])
        self.assertNotIn("REFUSED ", out.replace("WRONG-REFUSED ", ""), out[-3000:])
        self.assertIn("WRONG-REFUSED", out, out[-3000:])

    def test_same_names_as_the_sml_file(self):
        for name in FILES:
            sml = os.path.join(LIBRARY, name[: -len(".mktd1")] + ".ML")
            with self.subTest(name):
                self.assertEqual(lemma_names(os.path.join(THEORIES, name)), sml_names(sml))

    def test_budget(self):
        for name in FILES:
            sml = os.path.join(LIBRARY, name[: -len(".mktd1")] + ".ML")
            with self.subTest(name):
                self.assertLessEqual(os.path.getsize(os.path.join(THEORIES, name)), os.path.getsize(sml))


if __name__ == "__main__":
    unittest.main()
