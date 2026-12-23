#!/usr/bin/env python3
"""The experiment program/experiments/obt_extract_typed.ML (#8455): its programs, with SML types, give the values of
the programs of obt_extract.ML."""
import glob
import importlib.util
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_DIR)
from tools import theory_files  # noqa: E402
from tools.polyml import PROGRAM_DIR, run_polyml  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402

PATH = os.path.join(REPO_DIR, "program", "experiments", "obt_extract_typed.py")
spec = importlib.util.spec_from_file_location("obt_extract_typed", PATH)
typed = importlib.util.module_from_spec(spec)
spec.loader.exec_module(typed)

STANDARD = """
Type Bool Formation Bool : type ; Introduction true : Bool ; false : Bool ; End ;
Type Nat Formation Nat : type ; Introduction 0 : Nat ; (n : Nat) |- (succ n) : Nat ; End ;
Type List (A : type) Formation (List A) : type ; Introduction (nil A) : (List A) ; (h : A) (t : (List A)) |- (cons A h t) : (List A) ; End ;
Const ite (A : type) (c : Bool) (a : A) (b : A) |- (ite A c a b) : A ;
  Computation (A : type) (a : A) (b : A) |- (ite A true a b) =COMP= a : A ; (A : type) (a : A) (b : A) |- (ite A false a b) =COMP= b : A ; End ;
Const loop (n : Nat) |- (loop n) : Nat ; Computation (n : Nat) |- (loop n) =COMP= (loop n) : Nat ; End ;
Type Id (A : type) Formation (x : A) (y : A) |- (Id A x y) : type ; Introduction (x : A) |- (refl x) : (Id A x x) ; End ;
"""
# name, more definitions, the type of the term, the term, its value, the definitions without an SML type
CASES = [
    ("a type is data", "Const code (A : type) |- (code A) : Nat ; Computation (code Nat) =COMP= 1 : Nat ; (code Bool) =COMP= 2 : Nat ; End ;",
     "(List Nat)", "(cons Nat (code Nat) (cons Nat (code Bool) (nil Nat)))", "(cons Nat 1 (cons Nat 2 (nil Nat)))", ["code"]),
    ("a type is handed on to a rule that looks at it",
     "Const code (A : type) |- (code A) : Nat ; Computation (code Nat) =COMP= 1 : Nat ; (code Bool) =COMP= 2 : Nat ; End ;\n"
     "Const codeOf (A : type) (l : (List A)) |- (codeOf A l) : Nat ; Computation (A : type) (l : (List A)) |- (codeOf A l) =COMP= (succ (code A)) : Nat ; End ;",
     "Nat", "(codeOf Bool (cons Bool true (nil Bool)))", "3", ["code", "codeOf"]),
    ("a typed function calls one that is not",
     "Const code (A : type) |- (code A) : Nat ; Computation (code Nat) =COMP= 1 : Nat ; (code Bool) =COMP= 2 : Nat ; End ;\n"
     "Const next (n : Nat) |- (next n) : (List Nat) ; Computation (n : Nat) |- (next n) =COMP= (cons Nat (succ (code Bool)) (cons Nat n (nil Nat))) : (List Nat) ; End ;",
     "(List Nat)", "(next 4)", "(cons Nat 3 (cons Nat 4 (nil Nat)))", ["code"]),
    ("a constant without a computation rule stays a symbol",
     "Const c c : Nat ; End ;\nConst f (n : Nat) |- (f n) : (List Nat) ; Computation (n : Nat) |- (f n) =COMP= (cons Nat c (nil Nat)) : (List Nat) ; End ;",
     "(List Nat)", "(f 0)", "(cons Nat c (nil Nat))", ["f"]),
    ("a rule looks at the type in an introduction form",
     "Const which (A : type) (l : (List A)) |- (which A l) : Nat ; Computation (which Nat (nil Nat)) =COMP= 1 : Nat ; (which Bool (nil Bool)) =COMP= 2 : Nat ; End ;",
     "Nat", "(which Bool (nil Bool))", "2", ["which"]),
    ("an argument that nothing looks at does not end", "", "Nat", "(ite Nat true 0 (loop 0))", "0", []),
    ("an element that nothing looks at does not end",
     "Const second (l : (List Nat)) |- (second l) : Nat ; Computation (a : Nat) (b : Nat) (t : (List Nat)) |- (second (cons Nat a (cons Nat b t))) =COMP= b : Nat ; End ;",
     "Nat", "(second (cons Nat (loop 0) (cons Nat 7 (nil Nat))))", "7", []),
    ("such an argument passes a conversion",
     "Const code (A : type) (n : Nat) (m : Nat) |- (code A n m) : Nat ; Computation (n : Nat) (m : Nat) |- (code Nat n m) =COMP= m : Nat ; End ;",
     "Nat", "(code Nat (loop 0) 5)", "5", ["code"]),
    ("a result type that depends on a value, in a typed function",
     "Type F Formation (b : Bool) |- (F b) : type ; Computation (F true) =COMP= Nat : type ; (F false) =COMP= Bool : type ; End ;\n"
     "Const pick (b : Bool) |- (pick b) : (F b) ; Computation (pick true) =COMP= 3 : Nat ; (pick false) =COMP= true : Bool ; End ;\n"
     "Const use1 (n : Nat) |- (use1 n) : Nat ; Computation (n : Nat) |- (use1 n) =COMP= (succ (pick true)) : Nat ; End ;",
     "Nat", "(use1 0)", "4", ["pick", "use1"]),
    ("functions pass the conversion",
     "Const twice (A : type) (f(x : Nat) : Nat) (n : Nat) |- (twice A (x. (f x)) n) : Nat ;\n"
     "  Computation (f(x : Nat) : Nat) (n : Nat) |- (twice Nat (x. (f x)) n) =COMP= (f (f n)) : Nat ; End ;",
     "Nat", "(twice Nat (x. (succ x)) 5)", "7", ["twice"]),
    ("a premise that occurs twice", "Const eq (m : Nat) (n : Nat) |- (eq m n) : Bool ; Computation (n : Nat) |- (eq n n) =COMP= true : Bool ; End ;",
     "Bool", "(eq 3 3)", "true", ["eq"]),
    ("numbers declared in another way", "Type Num Formation Num : type ; Introduction one : Num ; End ;\n"
     "Const f (x : Num) |- (f x) : Num ; Computation (f one) =COMP= one : Num ; End ;", "Num", "(f one)", "one", []),
]


class TestObtExtractTyped(unittest.TestCase):
    def test_what_has_no_sml_type(self):
        for others in (True, False):
            body = "\n".join(f"""
              val _ = one ({sml_string(STANDARD + defs + chr(10) + "Thm it : " + ty + " := " + term + " ;")}, {sml_string(name)})
                handle e => print ("RESULT|" ^ {sml_string(name)} ^ "|" ^ exnMessage e ^ "|\\n");""" for name, defs, ty, term, _, _ in CASES)
            rc, out, err = run_polyml(f"""
            PolyML.print_depth 0;
            {typed.load(typed.EXTRACTOR)}
            {typed.load(["experiments/obt_typed_runtime.ML"])}
            structure Extracted = struct val values = [] : (string * (unit -> ObtRuntime.V)) list end;
            fun one (text, name) =
              let
                val blocks = ObtTypeChecker.read text
                val rejected = List.filter (fn v => isSome (#problem v)) (ObtTypeChecker.checkBlocks blocks)
                val (a, t) = case List.last blocks of ObtTypeChecker.TheoremBlock (_, a, t) => (a, t) | _ => raise Fail "no term"
                val (code, {{ universal, ... }}) = ObtExtractTyped.program {typed.options(tree=others, inline=others)} [] "Extracted" blocks [("it", a, t)]
                val path = OS.FileSys.tmpName ()
                val out = TextIO.openOut path
                val _ = (TextIO.output (out, code ^ ";\\nval found = case Extracted.values of [(_, v)] => ObtRuntime.show (v ()) | _ => \\"none\\";\\nval _ = print (found ^ \\"|\\");"); TextIO.closeOut out)
              in print ("RESULT|" ^ name ^ "|" ^ (if null rejected then "" else "rejected: " ^ valOf (#problem (hd rejected))));
                 PolyML.use path;
                 print (String.concatWith "," (List.map #1 universal) ^ "\\n"); OS.FileSys.remove path end;
            {body}
            """)
            self.assertEqual(rc, 0, out + err)
            results = {line.split("|")[1]: line.split("|")[2:] for line in out.splitlines() if line.startswith("RESULT|")}
            for name, _, _, _, value, universal in CASES:
                with self.subTest(name, tree_and_selectors=others):
                    found = results[name]
                    self.assertEqual((found[0], sorted(filter(None, found[1].split(",")))), (value, universal), out)

    def test_a_converted_value_goes_back_as_it_came(self):
        """What a loop hands to a function without an SML type and gets back carries one conversion, not one for each step."""
        rc, out, err = run_polyml(f"""
        PolyML.print_depth 0;
        {typed.load(typed.RUNTIME)}
        open ObtTypedRuntime;
        val nat = (ObtRuntime.now (ObtRuntime.C ("Nat", [])), to_Nat (), from_Nat ());
        val computed = ref 0;
        val list = ObtRuntime.now (ObtRuntime.C ("cons", [#1 nat, ObtRuntime.now (ObtRuntime.N 1), ObtRuntime.delay (fn () => (computed := !computed + 1; ObtRuntime.C ("nil", [#1 nat])))]));
        val there = argumentFrom (from_List nat) list : Nat List Th;
        fun back () = argumentTo (to_List nat) there = list;
        val first = back ();
        val rest = case force there of Cons (h, t) => if force h = 1 then t else raise Fail "head" | Nil => raise Fail "nil";
        val lazy = !computed = 0;
        val _ = case force rest of Nil => () | _ => raise Fail "rest";
        val _ = print ("RESULT " ^ String.concatWith " " (List.map Bool.toString [first, back (), lazy, !computed = 1]) ^ "\\n");
        """)
        self.assertEqual(rc, 0, out + err)
        self.assertIn("RESULT true true true true", out)

    def test_the_universal_program_without_optimizations(self):
        """obt_extract_universal.ML with both switches off writes the program of obt_extract.ML: what is measured as one is the other."""
        path = os.path.join(REPO_DIR, "program", "obt", "programs", "check.obt")
        files = theory_files.Files()
        texts = ", ".join(sml_string(files.texts[p]) for p in files.closure(path))
        rc, out, err = run_polyml(f"""
        PolyML.print_depth 0;
        {typed.load(typed.EXTRACTOR)}
        val blocks = List.concat (ObtFiles.readAll [{texts}]);
        val terms = [("t", ObtTypeChecker.Sym ("succ", [([], ObtTypeChecker.Sym ("0", []))]))];
        val same = ObtExtractUniversal.programOf {typed.options(tree=False, inline=False)} ["main"] "P" blocks terms = ObtExtract.programOf ["main"] "P" blocks terms;
        val _ = print ("RESULT " ^ Bool.toString same ^ "\\n");
        """)
        self.assertEqual(rc, 0, out + err)
        self.assertIn("RESULT true", out)

    def test_equations_of_the_repository(self):
        """The terms t and v of every theorem (Id A t v) have the same value in both programs."""
        paths = [p for folder in ("examples/obt", "examples/tutorial", "program/obt") for p in sorted(glob.glob(os.path.join(REPO_DIR, folder, "*.obt")))]
        body = ""
        for path in paths:
            files = theory_files.Files()
            texts = ", ".join(sml_string(files.texts[p]) for p in files.closure(path))
            body += f"\nval _ = file ({sml_string(os.path.relpath(path, REPO_DIR))}, [{texts}]) handle e => print (\"SKIPPED|\" ^ {sml_string(os.path.basename(path))} ^ \"|\" ^ exnMessage e ^ \"\\n\");"
        rc, out, err = run_polyml(f"""
        PolyML.print_depth 0;
        {typed.load(typed.EXTRACTOR)}
        {typed.load(["experiments/obt_typed_runtime.ML"])}
        structure Extracted = struct val values = [] : (string * (unit -> ObtRuntime.V)) list end;
        structure P = Extracted;
        val values = ref ([] : (string * (unit -> ObtRuntime.V)) list);
        fun compiled code =
          let val path = OS.FileSys.tmpName () val out = TextIO.openOut path
          in TextIO.output (out, code); TextIO.closeOut out; PolyML.use path; OS.FileSys.remove path; !values end;
        fun shown (l, v) = (l, ObtRuntime.show (v ()) handle ObtRuntime.Stuck _ => "stuck" | ObtTypedRuntime.Stuck _ => "stuck");
        fun file (name, texts) =
          let
            val blocks = List.concat (ObtFiles.readAll texts)
            val terms = List.concat (List.mapPartial
              (fn ObtTypeChecker.TheoremBlock (n, ObtTypeChecker.Sym ("Id", [(_, a), (_, t), (_, v)]), _) => SOME [(n ^ "<", a, t), (n ^ ">", a, v)] | _ => NONE) blocks)
          in
            if null terms then () else
            let
              val old = List.map shown (compiled (ObtExtract.programOf [] "P" blocks (List.map (fn (l, _, t) => (l, t)) terms) ^ ";\\nval _ = values := P.values;"))
              val (code, {{ typed, universal }}) = ObtExtractTyped.program {typed.options()} [] "Extracted" blocks terms
              val new = List.map shown (compiled (code ^ ";\\nval _ = values := Extracted.values;"))
              val differ = List.filter (fn (l, v) => not (List.exists (fn (m, w) => l = m andalso v = w) new)) old
            in print ("FILE|" ^ name ^ "|" ^ Int.toString (length old) ^ "|" ^ Int.toString (length differ) ^ "|" ^ Int.toString typed ^ "|" ^ Int.toString (length universal)
                      ^ "|" ^ String.concatWith ", " (List.map (fn (l, v) => l ^ " = " ^ v) differ) ^ "\\n") end
          end;
        {body}
        """)
        self.assertEqual(rc, 0, out + err)
        rows = [line.split("|") for line in out.splitlines() if line.startswith("FILE|")]
        self.assertTrue(any(r[1] == "examples/obt/programs.obt" and int(r[2]) > 0 for r in rows), out)
        self.assertEqual([r for r in rows if r[3] != "0"], [], out)
        self.assertNotIn("SKIPPED|", out)

    @unittest.skipUnless(shutil.which("gcc") and shutil.which("polyc"), "polyc links with gcc")
    def test_the_type_checker_gives_the_same_verdicts(self):
        """The typed program of check.obt prints the verdicts of obt_type_checker.ML. [WHY] Not those of the program of
        obt_extract.ML: that these are the same on the same files is what tests/test_obt_type_checker_verdicts.py checks, and
        that program takes most of the time."""
        source = os.path.join(REPO_DIR, "program", "obt", "programs", "check.obt")
        wrong = ["Thm a : Nat", "Type Nat Formation Nat : type ; Introduction 0 : Nat ; End ;\nThm a : Nat := b ;\nThm c : Nat := 0 ;\n",
                 STANDARD + "Thm t : (Id Nat (loop 0) 1) := (refl 1) ;\n", STANDARD + "Thm t : (Id Nat 0 1) := (refl 0) ;\n", "Thm x : A := \x01 ;"]
        texts = [("wrong text %d" % i, t.encode()) for i, t in enumerate(wrong)]
        for folder in ("examples/obt", "program/obt"):
            for path in sorted(glob.glob(os.path.join(REPO_DIR, folder, "*.obt"))):
                with open(path, "rb") as f:
                    texts.append((os.path.relpath(path, REPO_DIR), f.read()))
        with tempfile.TemporaryDirectory() as tmp:
            for i, (_, text) in enumerate(texts):
                with open(os.path.join(tmp, f"text{i}"), "wb") as f:
                    f.write(text)
            rc, out, err = run_polyml(f"""
            PolyML.print_depth 0;
            PolyML.use {sml_string(os.path.join(PROGRAM_DIR, "obt/obt_type_checker.ML"))};
            fun line ({{ block, part, kind, problem }} : ObtTypeChecker.Verdict) = String.concatWith "|" [block, part, kind, getOpt (problem, "-")] ^ "\\n";
            fun expected i =
              let
                val file = {sml_string(os.path.join(tmp, "text"))} ^ Int.toString i
                val given = TextIO.openIn file
                val text = TextIO.inputAll given before TextIO.closeIn given
                val answer = String.concat (List.map line (ObtTypeChecker.checkBlocks (ObtTypeChecker.read text))) handle ObtTypeChecker.ObtError m => "error: " ^ m ^ "\\n"
                val out = TextIO.openOut (file ^ ".expected")
              in TextIO.output (out, answer); TextIO.closeOut out end;
            val _ = List.app expected (List.tabulate ({len(texts)}, fn i => i));
            """)
            self.assertEqual(rc, 0, out + err)
            report = typed.write_program(source, os.path.join(tmp, "program"))
            self.assertIn("without an SML type: 0", report)
            for i, (name, text) in enumerate(texts):
                with self.subTest(name), open(os.path.join(tmp, f"text{i}.expected"), "rb") as f:
                    expected = f.read()
                    found = subprocess.run([os.path.join(tmp, "program")], input=text, capture_output=True, timeout=110, check=False)
                    self.assertEqual((found.returncode, found.stdout), (0, expected), found.stderr)
                    self.assertTrue(expected)


if __name__ == "__main__":
    unittest.main()
