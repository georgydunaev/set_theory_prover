"""Names in the derivations of MKTD1A (program/mktd1/site/derivation_names.ML, #8531) and their reader (derivation_reader.ML).

A name stands for a subtree that is written more than once. Its line stands before the first use. The reader writes the
names out and must give the texts that went in. The trees here are small ones of the test; that every derivation of the
library reads back is checked by the export itself (program/mktd1/site/mktd1_outline.ML)."""
import json
import os
import subprocess
import tempfile
import unittest

REPO = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
LOAD = ["shared/libs/000_use_all_libs.ML", "shared/html/html_common.ML", "mktd1/site/derivation_names.ML",
        "mktd1/site/derivation_reader.ML"]
# a tree is an atom, given by its text and its type, or an implication; the printer puts brackets around an inner one
MAIN = '''
datatype tree = Atom of string * int | Impl of tree * tree;
val names : tree DerivationNames.table = DerivationNames.table ();
fun show inner t =
  DerivationNames.add names (DerivationNames.Formula, t,
    case t of Atom (s, _) => s
            | Impl (a, b) => let val s = show true a ^ "->" ^ show true b in if inner then "(" ^ s ^ ")" else s end);
val a = Atom ("%s", 1);
val a2 = Atom ("%s", 2);
val b = Atom ("%s", 1);
val ab = Impl (a, b);
fun term s = DerivationNames.add names (DerivationNames.Term, Atom (s, 3), s);
val texts = [show false ab, show false (Impl (ab, b)), show false (Impl (b, ab)), show false a2, show false a2,
             show false (Impl (a, ab)), term "(%s)", term "(%s)", "once"];
val written = DerivationNames.written names (List.map DerivationNames.line texts);
fun str s = "\\"" ^ json_escape s ^ "\\"";
fun text ps = "[" ^ String.concatWith "," (List.map (fn DerivationNames.Text s => str s
                      | DerivationNames.Name (k, b) => (if b then "-" else "") ^ Int.toString k) ps) ^ "]";
fun name (sort, ps) = "{" ^ str (case sort of DerivationNames.Term => "term" | _ => "formula") ^ ":" ^ text ps ^ "}";
fun step ps = "{\\"rule\\":\\"R\\",\\"sequent\\":[\\"T\\",\\"[]\\"," ^ text ps ^ "]}";
val data = "{\\"postulates\\":[],\\"lines\\":[" ^
  String.concatWith "," (List.concat (List.map (fn (ns, ps) => List.map name ns @ [step ps]) written)) ^ "]}";
fun put (f, s) = let val out = TextIO.openOut f in TextIO.output (out, s); TextIO.closeOut out end;
fun outcome s = "[" ^ String.concatWith "," (List.map (str o #formula) (#steps (DerivationReader.read s))) ^ "]"
                handle DerivationReader.Refused why => str why;
val refused = List.map outcome %s;
val _ = put ("%s", "[" ^ String.concatWith "," (data :: outcome data :: refused) ^ "]");
val _ = OS.Process.exit OS.Process.success;
'''
LONG = "P(" + "x," * 25 + "x)"
SHORT = "b" * 30     # too short for a name
TERM = "y," * 25 + "y"
STEP = '{"rule":"R","sequent":["T","[]",%s]}'
BAD = ['{"postulates":[],"lines":[%s,{"formula":"A"}]}' % (STEP % "[1]"),                       # used before its line
       '{"postulates":[],"lines":[{"formula":["A",1]}]}',                                       # used in its own text
       '{"postulates":[],"lines":[{"rule":"R","premises":[1],"sequent":["T","[]","A"]}]}',      # no earlier step
       '{"postulates":[],"lines":[{"class":"A"}]}',                                             # an unknown sort
       '{"postulates":[],"lines":[]} x']


class TestDerivationNames(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as folder:
            target = os.path.join(folder, "out")
            bad = "[" + ",".join(json.dumps(b) for b in BAD) + "]"
            script = "".join(f'use "{name}";\n' for name in LOAD) + MAIN % (LONG, LONG, SHORT, TERM, TERM, bad, target)
            result = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "1500"], input=script, text=True,
                                    capture_output=True, cwd=os.path.join(REPO, "program"), timeout=110)
            if result.returncode:
                raise AssertionError(result.stdout[-2000:] + result.stderr[-2000:])
            with open(target, encoding="utf-8") as f:
                cls.data, cls.read, *cls.refused = json.load(f)

    def test_names(self):
        """Equal trees have one name, with or without brackets; trees that differ in what is not printed have two."""
        shown = [line if "sequent" not in line else line["sequent"][2] for line in self.data["lines"]]
        self.assertEqual(shown, [
            {"formula": [LONG]}, {"formula": [1, f"->{SHORT}"]}, [2], [-2, f"->{SHORT}"], [f"{SHORT}->", -2],
            {"formula": [LONG]}, [3], [3], [1, "->", -2],
            {"term": [f"({TERM})"]}, [4], [4], ["once"]])

    def test_reader(self):
        ab = f"{LONG}->{SHORT}"
        self.assertEqual(self.read, [ab, f"({ab})->{SHORT}", f"{SHORT}->({ab})", LONG, LONG, f"{LONG}->({ab})",
                                     f"({TERM})", f"({TERM})", "once"])

    def test_refused(self):
        for answer in self.refused:
            self.assertIsInstance(answer, str)
        self.assertEqual(len(self.refused), len(BAD))


if __name__ == "__main__":
    unittest.main()
