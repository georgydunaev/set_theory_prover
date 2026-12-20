#!/usr/bin/env python3
"""PLAN 12 (#8480): each program/mktd1/theories/*.mktd1 file, read by
program/mktd1/theories/mktd1_reader.ML, proves exactly the statements that the SML library file it
translates (program/mktd1/library/<same stem>.ML) names, within the size budget; a wrong step is
refused. Loads the MKTD1 library, which reads the .mktd1 files (mktd1/library/foundations.ML), from
the heap of tools/heap_debug.sh (saved first when it is stale, which takes minutes); then each SML
file is loaded on top: Thm.name_theorem refuses a name that already names another statement.

[WHY] Once the SML file is deleted, its statements stay the specification: RECORDED holds them as
AnsiiParser.printAnsiiTruth printed them from the SML theorems before the deletion, and the size
budget of the deleted file is in tools/mktd1_source_sizes.py (DELETED_SML)."""

import os
import re
import subprocess
import tempfile
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
from mktd1_source_sizes import DELETED_SML  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
THEORIES = os.path.join(ROOT, "program", "mktd1", "theories")
LIBRARY = os.path.join(ROOT, "program", "mktd1", "library")
FILES = sorted(f for f in os.listdir(THEORIES) if f.endswith(".mktd1"))

# the statements of the deleted SML files, file by file, in the order of the file
RECORDED = {
    "kuratowski_injectivity.mktd1": [
        ("lem_kuratowski_pair_injective",
         '(forall (a:Class)forall (b:Class)forall (c:Class)forall (d:Class)((((a set) /\\ (b set)) /\\ ((c set) /\\ (d set))) --> ((opairK(a,b)=opairK(c,d)) --> ((a=c) /\\ (b=d)))))'),
    ],
    "type_conditionals.mktd1": [
        ("thm_simple_conditional_true",
         '(forall (A:Class)forall (B:Class)([| IF T THEN A ELSE B FI |]=A))'),
        ("thm_simple_conditional_false",
         '(forall (A:Class)forall (B:Class)([| IF F THEN A ELSE B FI |]=B))'),
        ("thm_dependent_conditional_true",
         '(forall (x:Class)forall (y:Class)forall (X:Class)forall (Y:Class)((x in X) --> ([| IF T THEN x ELSE y FI |] in [| IF T THEN X ELSE Y FI |])))'),
        ("thm_dependent_conditional_false",
         '(forall (x:Class)forall (y:Class)forall (X:Class)forall (Y:Class)((y in Y) --> ([| IF F THEN x ELSE y FI |] in [| IF F THEN X ELSE Y FI |])))'),
    ],
    "universal_class_cardinality.mktd1": [
        ("thm_cardinality_of_universal_class", "(|V|=On)"),
        ("thm_ordinals_cardinal", "Card(On)"),
    ],
    "universal_class_tightness.mktd1": [
        ("thm_universal_tightness_iff_proper_class_injections",
         '(Tight(V) <--> (forall (B:Class)((B proper) --> (V <= B))))'),
        ("thm_universal_tightness_implies_ordinal_injection",
         '(Tight(V) --> (V <= On))'),
    ],
    "unordered_set_pair.mktd1": [
        ("thm_unordered_set_pair",
         '(forall (a:Class)forall (b:Class)(((a set) /\\ (b set)) --> (({a,b} set) /\\ forall (z:Class)((z in {a,b}) <--> ((z=a) \\/ (z=b))))))'),
        ("thm_singleton_is_set",
         '(forall (a:Class)((a set) --> ({a} set)))'),
    ],
}


def sml_file(name):
    return os.path.join(LIBRARY, name[: -len(".mktd1")] + ".ML")


WITH_SML = [f for f in FILES if os.path.exists(sml_file(f))]
# shared files of general lemmas (decision mktd1/shared-lemmas): no SML file, no budget of their own
SHARED = [f for f in FILES if f not in WITH_SML and f[: -len(".mktd1")] not in DELETED_SML]

SCRIPT = r'''
fun lemmas path = List.mapPartial (fn Mktd1Reader.Lemma l => SOME l | _ => NONE) (Mktd1Reader.readEntries path);
fun check path = (List.app (fn {name, theorem, ...} =>
    print ((if Thm.Stmt_Expression theorem = Thm.Stmt_Expression (Thm.named_theorem name) then "SAME " else "DIFFERENT ") ^ name ^ "\n"
           ^ "STMT " ^ name ^ " " ^ AnsiiParser.printAnsiiTruth (SeqKitBase.concl theorem) ^ "\n"))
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
            sml_paths = ", ".join('"mktd1/library/%s.ML"' % f[: -len(".mktd1")] for f in WITH_SML)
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
        for name in WITH_SML:
            self.assertIn("SML-SAME mktd1/library/%s.ML\n" % name[: -len(".mktd1")], out, out[-3000:])
        for name in FILES:
            if name not in WITH_SML and name not in SHARED:
                for lemma, statement in RECORDED[name]:
                    self.assertIn("STMT %s %s\n" % (lemma, statement), out, out[-3000:])
        self.assertNotIn("DIFFERENT", out, out[-3000:])
        self.assertNotIn("REFUSED ", out.replace("WRONG-REFUSED ", ""), out[-3000:])
        self.assertIn("WRONG-REFUSED", out, out[-3000:])

    def test_same_names_as_the_sml_file(self):
        for name in (f for f in FILES if f not in SHARED):
            with self.subTest(name):
                expected = (sml_names(sml_file(name)) if name in WITH_SML
                            else [lemma for lemma, _ in RECORDED[name]])
                self.assertEqual(lemma_names(os.path.join(THEORIES, name)), expected)

    def test_budget(self):
        for name in (f for f in FILES if f not in SHARED):
            with self.subTest(name):
                budget = (os.path.getsize(sml_file(name)) if name in WITH_SML
                          else DELETED_SML[name[: -len(".mktd1")]])
                self.assertLessEqual(os.path.getsize(os.path.join(THEORIES, name)), budget)


if __name__ == "__main__":
    unittest.main()
