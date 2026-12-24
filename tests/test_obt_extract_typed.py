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
import time_limit

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_DIR)
from tools import file_commands, theory_files  # noqa: E402
from tools.polyml import run_polyml  # noqa: E402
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
    ("a loop gives a list to a function written with an eliminator and gets it back",
     "Const list_rec (A : type) (P(l : (List A)) : type) (y : (P (nil A))) (z(x : A) (l : (List A)) (r : (P l)) : (P (cons A x l))) (l : (List A)) |- (list_rec A P y z l) : (P l) ;\n"
     "  Computation (A : type) (P(l : (List A)) : type) (y : (P (nil A))) (z(x : A) (l : (List A)) (r : (P l)) : (P (cons A x l))) |- (list_rec A P y z (nil A)) =COMP= y : (P (nil A)) ;\n"
     "  (A : type) (P(l : (List A)) : type) (y : (P (nil A))) (z(x : A) (l : (List A)) (r : (P l)) : (P (cons A x l))) (x : A) (l : (List A))\n"
     "    |- (list_rec A P y z (cons A x l)) =COMP= (z x l (list_rec A P y z l)) : (P (cons A x l)) ; End ;\n"
     "Const last (n : Nat) (l : (List Nat)) |- (last n l) : (List Nat) ; Computation (n : Nat) (l : (List Nat))\n"
     "  |- (last n l) =COMP= (list_rec Nat (k. (List Nat)) (cons Nat n (nil Nat)) (h. t. r. (cons Nat h r)) l) : (List Nat) ; End ;\n"
     "Const down (n : Nat) (l : (List Nat)) |- (down n l) : (List Nat) ; Computation (l : (List Nat)) |- (down 0 l) =COMP= l : (List Nat) ;\n"
     "  (n : Nat) (l : (List Nat)) |- (down (succ n) l) =COMP= (down n (last n l)) : (List Nat) ; End ;",
     "(List Nat)", "(down 3 (nil Nat))", "(cons Nat 2 (cons Nat 1 (cons Nat 0 (nil Nat))))", ["last", "list_rec"]),
    ("a premise that occurs twice", "Const eq (m : Nat) (n : Nat) |- (eq m n) : Bool ; Computation (n : Nat) |- (eq n n) =COMP= true : Bool ; End ;",
     "Bool", "(eq 3 3)", "true", ["eq"]),
    ("numbers declared in another way", "Type Num Formation Num : type ; Introduction one : Num ; End ;\n"
     "Const f (x : Num) |- (f x) : Num ; Computation (f one) =COMP= one : Num ; End ;", "Num", "(f one)", "one", []),
]


class TestObtExtractTyped(unittest.TestCase):
    def test_what_has_no_sml_type(self):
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
            val (code, {{ universal, ... }}) = ObtExtractTyped.program [] "Extracted" blocks [("it", a, t)]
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
            with self.subTest(name):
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

    def test_numbers_and_bytes(self):
        """What no program of the other tests looks at: subtraction below 0, and the bits of a byte, the highest first."""
        rc, out, err = run_polyml(f"""
        PolyML.print_depth 0;
        {typed.load(typed.RUNTIME)}
        open ObtTypedRuntime;
        fun ofBits (a, b, c, d, e, f, g, h) =
          List.foldl (fn (x, n) => 2 * n + (case force x of B1 => 1 | B0 => 0)) 0 [a, b, c, d, e, f, g, h];
        val bytes = List.tabulate (256, fn k => ofBits (bits (B k)) = k andalso code (Bits (bits (B k))) = k);
        val _ = print ("RESULT " ^ String.concatWith " " (List.map Bool.toString
          [minusNat (3, 5) = 0, minusNat (5, 3) = 2, minusNat (3, 3) = 0, List.all (fn b => b) bytes]) ^ "\\n");
        """)
        self.assertEqual(rc, 0, out + err)
        self.assertIn("RESULT true true true true", out)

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
              val (code, {{ typed, universal }}) = ObtExtractTyped.program [] "Extracted" blocks terms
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

    def test_the_type_checker_gives_the_same_verdicts(self):
        """The typed program of check.obt gives the text of the verdicts of obt_type_checker.ML.
        [WHY] Not compared with the program of obt_extract.ML, which takes most of the time: that it gives these verdicts
        on the same files is what tests/test_obt_type_checker_verdicts.py checks. All in one process: an executable takes
        a part of a second to begin and end, for every text."""
        wrong = ["Thm a : Nat", "Type Nat Formation Nat : type ; Introduction 0 : Nat ; End ;\nThm a : Nat := b ;\nThm c : Nat := 0 ;\n",
                 STANDARD + "Thm t : (Id Nat (loop 0) 1) := (refl 1) ;\n", STANDARD + "Thm t : (Id Nat 0 1) := (refl 0) ;\n", "Thm x : A := \x01 ;"]
        texts = [("wrong text %d" % i, t) for i, t in enumerate(wrong)]
        for folder in ("examples/obt", "program/obt"):
            for path in sorted(glob.glob(os.path.join(REPO_DIR, folder, "*.obt"))):
                with open(path, encoding="utf-8") as f:
                    texts.append((os.path.relpath(path, REPO_DIR), f.read()))
        files = theory_files.Files()
        program = ", ".join(sml_string(files.texts[p]) for p in files.closure(os.path.join(REPO_DIR, "program", "obt", "programs", "check.obt")))
        rc, out, err = run_polyml(f"""
        PolyML.print_depth 0;
        {typed.load(typed.EXTRACTOR)}
        {typed.load(["experiments/obt_typed_runtime.ML"])}
        structure Extracted = struct fun s_main (_ : ObtTypedRuntime.String ObtTypedRuntime.Th) = ObtTypedRuntime.S "not loaded" end;
        val (code, {{ universal, ... }}) = ObtExtractTyped.program ["main"] "Extracted" (List.concat (ObtFiles.readAll [{program}])) [];
        val _ = print ("UNIVERSAL " ^ Int.toString (length universal) ^ "\\n");
        val path = OS.FileSys.tmpName ();
        val _ = let val out = TextIO.openOut path in TextIO.output (out, code); TextIO.closeOut out; PolyML.use path; OS.FileSys.remove path end;
        local open ObtTypedRuntime in
          fun textOf (S s) = s
            | textOf (Implode l) =
                let fun go (l, seen) = case force l of Nil => String.implode (List.rev seen) | Cons (u, rest) => go (rest, Char.chr (codeOf u) :: seen)
                in go (l, []) end
          (* the text as the terminal gives it, a list that is made when it is looked at *)
          fun found text = textOf (Extracted.s_main (Now (Implode (bytesFrom (text, 0)))))
        end;
        fun line ({{ block, part, kind, problem }} : ObtTypeChecker.Verdict) = String.concatWith "|" [block, part, kind, getOpt (problem, "-")] ^ "\\n";
        fun expected text = String.concat (List.map line (ObtTypeChecker.checkBlocks (ObtTypeChecker.read text)))
          handle ObtTypeChecker.ObtError m => "error: " ^ m ^ "\\n";
        fun compared (name, text) =
          let val e = expected text val f = found text handle x => "exception " ^ exnMessage x
          in print ((if e <> "" andalso e = f then "SAME " else "DIFFER ") ^ name ^ "\\n"); if e = f then () else print (f ^ "\\n") end;
        val _ = List.app compared [{", ".join(f"({sml_string(n)}, {sml_string(t)})" for n, t in texts)}];
        """)
        self.assertEqual(rc, 0, out + err)
        self.assertIn("UNIVERSAL 0\n", out)
        self.assertEqual([line for line in out.splitlines() if line.startswith("SAME ")], ["SAME " + name for name, _ in texts], out[-3000:])

    @unittest.skipUnless(shutil.which("gcc") and shutil.which("polyc"), "polyc links with gcc")
    def test_an_executable_and_the_terminal(self):
        """The executable prints what that of ./obelisk compile prints; a program that is stuck fails."""
        source = os.path.join(REPO_DIR, "examples", "obt", "calculator.obt")
        with tempfile.TemporaryDirectory() as tmp:
            outputs = []
            self.assertEqual(file_commands.cmd_compile_obt(source, os.path.join(tmp, "old")), 0)
            typed.write_program(source, os.path.join(tmp, "new"))
            for name in ("old", "new"):
                found = subprocess.run([os.path.join(tmp, name)], input=b"12 + 30\n12345678901234567890 * 10\nwrong\n\n", capture_output=True, timeout=time_limit.SECONDS, check=False)
                outputs.append((found.returncode, found.stdout))
            self.assertEqual(outputs[0], outputs[1])
            self.assertIn(b"42", outputs[1][1])
            self.assertIn(b"123456789012345678900", outputs[1][1])
            stuck = os.path.join(tmp, "stuck.obt")
            with open(source, encoding="utf-8") as f, open(stuck, "w", encoding="utf-8") as g:
                g.write(f.read().replace("Const main (input : String)", """Const first (l : (List Nat)) |- (first l) : (List Nat) ;
  Computation (c : Nat) (cs : (List Nat)) |- (first (cons Nat c cs)) =COMP= (cons Nat c (nil Nat)) : (List Nat) ; End ;
Const main (input : String)""", 1).split("Computation\n    (input : String)")[0]
                        + "Computation\n    (input : String) |- (main input) =COMP= (fromCodes (first (codes input))) : String ;\nEnd ;\n")
            typed.write_program(stuck, os.path.join(tmp, "stuck"))
            for given, status, printed in ((b"7", 0, b"7"), (b"", 1, b"")):
                found = subprocess.run([os.path.join(tmp, "stuck")], input=given, capture_output=True, timeout=time_limit.SECONDS, check=False)
                self.assertEqual((found.returncode, found.stdout), (status, printed), found.stderr)


if __name__ == "__main__":
    unittest.main()
