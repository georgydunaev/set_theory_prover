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
    "cardinal_bounds.mktd1": [
        ("lem_cardinality_inclusion_from_ordinal_bounds",
         '(forall (X:Class)forall (D:Class)((forall (a in On)((D <= a) --> (X <= a))) --> (|X| c= |D|)))'),
        ("thm_set_by_ordinal_injection_bounds",
         '(forall (X:Class)forall (D:Class)((D set) --> ((forall (a in On)((D <= a) --> (X <= a))) --> (X set))))'),
    ],
    "empty_recursion_approximation.mktd1": [
        ("thm_empty_recursion_approximation",
         '(forall (G:Class)ApproxOn(G,EmptySet,EmptySet))'),
    ],
    "kuratowski_injectivity.mktd1": [
        ("lem_kuratowski_pair_injective",
         '(forall (a:Class)forall (b:Class)forall (c:Class)forall (d:Class)((((a set) /\\ (b set)) /\\ ((c set) /\\ (d set))) --> ((opairK(a,b)=opairK(c,d)) --> ((a=c) /\\ (b=d)))))'),
    ],
    "projection_sets.mktd1": [
        ("lem_tagged_projection_set",
         '(forall (s:Class)forall (L:Class)((L set) --> (pr(s)(L) set)))'),
        ("lem_dunaev_pair_set_iff",
         '(forall (A:Class)forall (B:Class)(((A,B) set) <--> ((A set) /\\ (B set))))'),
        ("lem_value_at_proper_class",
         '(forall (F:Class)forall (a:Class)((a proper) --> (F(a)=V)))'),
        ("lem_von_neumann_stage_at_on",
         '(VStageGraph(On)=V)'),
    ],
    "proper_universe.mktd1": [
        ("lem_proper_tight_class_is_universal",
         '(forall (U:Class)(((U proper) /\\ Tight(U)) --> (U=V)))'),
        ("lem_proper_universe_eq_von_neumann_stage",
         '(forall (U:Class)(((U proper) /\\ (U class-universe)) --> (NonemptyLimitOrd((U n+ On)) /\\ (U=VStageGraph((U n+ On))))))'),
    ],
    "regularity.mktd1": [
        ("thm_epsilon_induction_iff_regularity",
         '((forall (X:Class)((Power(X) c= X) --> (V c= X))) <--> (forall (A:Class)((exists (x:Class)(x in A)) --> exists (x in A)(forall (y in x)(~(y in A))))))'),
        ("thm_regularity",
         '(forall (A:Class)((exists (x:Class)(x in A)) --> exists (x in A)(forall (y in x)(~(y in A)))))'),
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
    "universal_class_size.mktd1": [
        ("thm_set_less_than_universal_class", "(forall (B in V)(B < V))"),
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
val _ = (ignore (Mktd1Reader.readEntries "DEF_RULE_FILE");
         if Thm.Stmt_Expression (Thm.named_theorem "lem_test_def_and_rule") =
            Thm.Stmt_Expression (Mktd1Reader.theorem "lem_test_def_and_rule") andalso
            List.exists (fn (n, _) => n = "rul_test_and_comm") (!SeqKitBase.alias_notes)
         then print ("DEF-RULE-OK " ^ AnsiiParser.printAnsiiTruth (SeqKitBase.concl (Mktd1Reader.theorem "lem_test_def_and_rule")) ^ "\n")
         else print "DEF-RULE-ERR mismatch\n")
        handle e => print ("DEF-RULE-ERR " ^ exnMessage e ^ "\n");
val _ = (Mktd1Reader.readEntries "BAD_DEF_FILE"; print "BAD-DEF-ACCEPTED\n")
        handle Mktd1Reader.Mktd1Error m => print ("BAD-DEF-REFUSED " ^ m ^ "\n");
val _ = (Mktd1Reader.readEntries "BAD_RULE_FILE"; print "BAD-RULE-ACCEPTED\n")
        handle Mktd1Reader.Mktd1Error m => print ("BAD-RULE-REFUSED " ^ m ^ "\n");
'''

WRONG = """theory MKTD1;
lemma wrong : forall A B. IF T THEN A ELSE B FI = B
proof take A B; show IF T THEN A ELSE B FI = B by use (if_true {T} [A, B]) top; qed;
"""

DEF_RULE = """theory MKTD1;
definition def_test_sub_self (X) : TestSubSelf(X) <--> X c= X;
definition def_test_pair_self (X) : testPairSelf(X) = {X, X};
definition def_test_mem_sub (A) elem z : z in TestMemSub(A) <--> z set /\\ z c= A;
defAlias def_test_sub_self_alias := def_test_sub_self;
rule rul_test_and_comm [A B] (h : A c= B /\\ B c= A) : B c= A /\\ A c= B
proof
  show B c= A /\\ A c= B by andI (andE2 h) (andE1 h);
qed;
lemma lem_test_def_and_rule : forall X. X set --> TestSubSelf(X) /\\ (X in TestMemSub(X)) /\\ (testPairSelf(X) = {X, X})
proof
  take X; assume sx : X set;
  have sub : X c= X by eqSub1 (refl [X]);
  have p1 : TestSubSelf(X) by bwd (unfold def_test_sub_self_alias [X]) sub;
  have sw : X c= X /\\ X c= X by rul_test_and_comm [X, X] (andI sub sub);
  have p2 : X in TestMemSub(X) by bwd (unfold def_test_mem_sub [X, X]) (andI sx (andE1 sw));
  have p3 : testPairSelf(X) = {X, X} by unfold def_test_pair_self [X];
  show TestSubSelf(X) /\\ (X in TestMemSub(X)) /\\ (testPairSelf(X) = {X, X}) by andI p1 (andI p2 p3);
qed;
"""

BAD_DEF = """theory MKTD1;
definition def_bad_unclosed (X) : BadUnclosed(X) <--> X = Y;
"""

BAD_RULE = """theory MKTD1;
rule rul_bad [A B] (h : A c= B) : B c= A
proof
  show B c= A by h;
qed;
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
            def_rule = os.path.join(tmp, "def_rule.mktd1")
            with open(def_rule, "w", encoding="utf-8") as f:
                f.write(DEF_RULE)
            bad_def = os.path.join(tmp, "bad_def.mktd1")
            with open(bad_def, "w", encoding="utf-8") as f:
                f.write(BAD_DEF)
            bad_rule = os.path.join(tmp, "bad_rule.mktd1")
            with open(bad_rule, "w", encoding="utf-8") as f:
                f.write(BAD_RULE)
            paths = ", ".join('"mktd1/theories/%s"' % f for f in FILES)
            sml_paths = ", ".join('"mktd1/library/%s.ML"' % f[: -len(".mktd1")] for f in WITH_SML)
            script = os.path.join(tmp, "check.ML")
            with open(script, "w", encoding="utf-8") as f:
                f.write(
                    SCRIPT.replace("SML_PATHS", sml_paths)
                    .replace("PATHS", paths)
                    .replace("WRONG_FILE", wrong)
                    .replace("DEF_RULE_FILE", def_rule)
                    .replace("BAD_DEF_FILE", bad_def)
                    .replace("BAD_RULE_FILE", bad_rule)
                )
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
        self.assertNotIn("REFUSED ", out.replace("WRONG-REFUSED ", "").replace("BAD-DEF-REFUSED ", "").replace("BAD-RULE-REFUSED ", ""), out[-3000:])
        self.assertIn("WRONG-REFUSED", out, out[-3000:])
        self.assertIn("DEF-RULE-OK ", out, out[-3000:])
        self.assertNotIn("DEF-RULE-ERR", out, out[-3000:])
        self.assertIn("BAD-DEF-REFUSED", out, out[-3000:])
        self.assertIn("BAD-RULE-REFUSED", out, out[-3000:])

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
