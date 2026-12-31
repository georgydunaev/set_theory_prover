#!/usr/bin/env python3
"""The typed translation of theory files (program/obt/obt_extract_typed.ML): its programs print what those of obt_extract.ML
print, a file without such a program is refused with the reason, and the same translation written as a theory file
(obt_extract_typed.obt) gives the same texts and reasons, for its own program too (the fixpoint)."""
import os
import sys
import unittest

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_DIR)
from tools import theory_files  # noqa: E402
from tools.file_commands import program_with_runtime  # noqa: E402
from tools.polyml import PROGRAM_DIR, run_polyml  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402

LOAD = "PolyML.print_depth 0;\n" + "".join(
    f"PolyML.use {sml_string(os.path.join(PROGRAM_DIR, name))};\n" for name in (
        "obt/obt_type_checker.ML", "obt/obt_files.ML", "obt/obt_runtime.ML", "obt/obt_console.ML", "obt/obt_extract.ML", "obt/obt_extract_typed.ML",
        "experiments/cakeml/obt_platform_sml.ML", "obt/obt_typed_runtime.ML")) + r"""
structure Extracted = struct end;
(* the text is a program that sets `result` *)
val result = ref (fn (_ : string) => "");
fun compiled text =
  let val path = OS.FileSys.tmpName () val out = TextIO.openOut path
  in TextIO.output (out, text); TextIO.closeOut out; PolyML.use path; OS.FileSys.remove path; !result end;
fun typed text = compiled (text ^ ";\nval _ = result := (fn s => ObtTypedRuntime.textOf (Extracted.s_main (ObtTypedRuntime.Now (ObtTypedRuntime.S s))));");
structure ObtTypedRuntime =
struct
  open ObtTypedRuntime
  fun textOf (S s) = s
    | textOf (Implode l) =
        let fun go (l, seen) = case force l of Nil => String.implode (List.rev seen) | Cons (u, rest) => go (rest, Char.chr (codeOf u) :: seen)
        in go (l, []) end
end;
structure ObtConsole =
struct
  open ObtConsole
  fun textOf v =
    case v of
        ObtRuntime.S s => s
      | ObtRuntime.C ("implode", [l]) =>
          let fun go (l, seen) =
                case ObtRuntime.force l of ObtRuntime.C ("cons", [_, u, rest]) => go (rest, Char.chr (valOf (ObtRuntime.byteCode u)) :: seen) | _ => String.implode (List.rev seen)
          in go (l, []) end
      | v => ObtRuntime.show v
end;
fun universal blocks =
  compiled (ObtExtract.programOf ["main"] "Extracted" blocks [] ^ ";\nval _ = result := (fn s => ObtConsole.textOf (Extracted.s_main [ObtRuntime.now (ObtRuntime.S s)]));");
fun written blocks = case ObtExtractTyped.written "Extracted" blocks of ObtExtractTyped.Program p => "TEXT " ^ p | ObtExtractTyped.NoTypes why => "ERROR " ^ why;
"""

COMPILE = os.path.join(REPO_DIR, "program", "obt", "programs", "compile.obt")
# the translation written as a theory file, as a typed program: `ours` gives what `written` gives
OURS = f"""
val own = {sml_string(theory_files.Files().whole(COMPILE))};
val ownText = case written (ObtTypeChecker.read own) of t => String.extract (t, 5, NONE);
val _ = compiled ownText;
structure Self = Extracted;
fun ours text =
  let open ObtTypedRuntime in
    case Self.s_read (Now (S text)) of
        Self.C_ok'2 bs => (case Self.s_extractTyped (Now (S "Extracted"), bs) of
                               Self.C_ok'2 t => "TEXT " ^ textOf (force t) | Self.C_err'2 m => "ERROR " ^ textOf (force m))
      | Self.C_err'2 m => "READ " ^ textOf (force m)
  end;
"""

LIST_REC = """
Const listRec (A : type) (P(l : (List A)) : type) (y : (P (nil A))) (z(x : A) (l : (List A)) (r : (P l)) : (P (cons A x l))) (l : (List A)) |- (listRec A P y z l) : (P l) ;
  Computation
    (A : type) (P(l : (List A)) : type) (y : (P (nil A))) (z(x : A) (l : (List A)) (r : (P l)) : (P (cons A x l))) |- (listRec A P y z (nil A)) =COMP= y : (P (nil A)) ;
    (A : type) (P(l : (List A)) : type) (y : (P (nil A))) (z(x : A) (l : (List A)) (r : (P l)) : (P (cons A x l))) (x : A) (l : (List A))
      |- (listRec A P y z (cons A x l)) =COMP= (z x l (listRec A P y z l)) : (P (cons A x l)) ; End ;
"""
# join and pack of std/sml.obt
STRINGS = """Const join (s : String) (t : String) |- (join s t) : String ;
Computation (l : (List UChar8)) (m : (List UChar8)) |- (join (implode l) (implode m)) =COMP= (implode (append UChar8 l m)) : String ; End ;
Const pack (l : (List Nat)) |- (pack l) : String ; Computation (pack (nil Nat)) =COMP= (implode (nil UChar8)) : String ;
(n : Nat) (l : (List Nat)) |- (pack (cons Nat n l)) =COMP= (ite String (lt n 256) (join (charString n) (pack l)) (pack l)) : String ; End ;
"""
LOOP = "Const loop (n : Nat) |- (loop n) : Nat ; Computation (n : Nat) |- (loop n) =COMP= (loop n) : Nat ; End ;\n"
CODE = "Const code (A : type) |- (code A) : Nat ; Computation (code Nat) =COMP= 1 : Nat ; (code Bool) =COMP= 2 : Nat ; End ;\n"
TREE = """
Type Tree (A : type) Formation (Tree A) : type ; Introduction (leaf A) : (Tree A) ; (l : (Tree A)) (x : A) (r : (Tree A)) |- (fork A l x r) : (Tree A) ; End ;
Type Item Formation Item : type ; Introduction (n : Nat) (s : String) (b : Bool) |- (item n s b) : Item ; (ts : (List (Tree Item))) |- (many ts) : Item ; End ;
Const eqTree (s : (Tree Item)) (t : (Tree Item)) |- (eqTree s t) : Bool ;
  Computation (t : (Tree Item)) |- (eqTree t t) =COMP= true : Bool ; (s : (Tree Item)) (t : (Tree Item)) |- (eqTree s t) =COMP= false : Bool ; End ;
Const build (n : Nat) (s : String) |- (build n s) : (Tree Item) ;
  Computation (s : String) |- (build 0 s) =COMP= (leaf Item) : (Tree Item) ;
    (n : Nat) (s : String) |- (build (succ n) s) =COMP= (fork Item (build n s) (many (cons (Tree Item) (fork Item (leaf Item) (item n s true) (leaf Item)) (nil (Tree Item)))) (build n s)) : (Tree Item) ; End ;
"""
YES = "(ite String %s \"yes\" \"no\")"
# name, definitions, the text that main gives for the input "abc", what it prints, the reason why it has no types or None
CASES = [
    ("a premise twice, equal numbers", "Const eq (m : Nat) (n : Nat) |- (eq m n) : Bool ; Computation (n : Nat) |- (eq n n) =COMP= true : Bool ; (m : Nat) (n : Nat) |- (eq m n) =COMP= false : Bool ; End ;",
     f"(cat {YES % '(eq 3 (plus 1 2))'} {YES % '(eq 3 4)'})", "yesno", None),
    ("a premise twice, trees of the file with a type as parameter", TREE,
     f"(cat {YES % '(eqTree (build 3 input) (build 3 (cat input empty)))'} {YES % '(eqTree (build 3 input) (build 3 (cat input input)))'})", "yesno", None),
    ("a premise twice, a value of any type", "Const eq (A : type) (m : A) (n : A) |- (eq A m n) : Bool ; Computation (A : type) (n : A) |- (eq A n n) =COMP= true : Bool ; End ;",
     YES % "(eq Nat 3 3)", "yes", "eq: a comparison of values of any type"),
    ("two types with a constructor of one name", "Type T Formation T : type ; Introduction (n : Nat) |- (entry n) : T ; End ;\n"
     "Type U Formation U : type ; Introduction (n : Nat) (t : T) |- (entry n t) : U ; End ;\n"
     "Const f (u : U) |- (f u) : Nat ; Computation (n : Nat) (m : Nat) |- (f (entry n (entry m))) =COMP= (plus n m) : Nat ; End ;", "(number (f (entry 3 (entry 4))))", "7", None),
    ("a type is data", CODE, "(number (code Bool))", "2", "code: a rule looks at a type"),
    ("a type inside an introduction form", "Const which (A : type) (l : (List A)) |- (which A l) : Nat ; Computation (which Nat (nil Nat)) =COMP= 1 : Nat ; (which Bool (nil Bool)) =COMP= 2 : Nat ; End ;",
     "(number (which Bool (nil Bool)))", "2", "which: a rule looks at a type"),
    ("an eliminator", LIST_REC, "(number (listRec Nat (k. Nat) 0 (h. t. r. (succ r)) (codes input)))", "3", "listRec: a family of types"),
    ("a constant without a rule", "Const c c : Nat ; End ;", "(number (ite Nat true 5 c))", "5", "main: c has no computation rule"),
    ("a function that calls itself for another type", "Const depth (A : type) (n : Nat) (x : A) |- (depth A n x) : Nat ;\n"
     "Computation (A : type) (x : A) |- (depth A 0 x) =COMP= 0 : Nat ; (A : type) (n : Nat) (x : A) |- (depth A (succ n) x) =COMP= (succ (depth (List A) n (cons A x (nil A)))) : Nat ; End ;",
     "(number (depth Nat 3 0))", "3", "depth: a function calls itself for another type"),
    ("an argument that nothing looks at does not end", LOOP, "(number (ite Nat true 1 (loop 0)))", "1", None),
    ("an element that nothing looks at does not end", LOOP + "Const second (l : (List Nat)) |- (second l) : Nat ;\n"
     "Computation (a : Nat) (b : Nat) (t : (List Nat)) |- (second (cons Nat a (cons Nat b t))) =COMP= b : Nat ; End ;", "(number (second (cons Nat (loop 0) (cons Nat 7 (nil Nat)))))", "7", None),
    ("the second argument is looked at first, and the first one does not end", LOOP + "Const f (a : Nat) (b : Nat) (c : Nat) |- (f a b c) : Nat ;\n"
     "Computation (a : Nat) (c : Nat) |- (f a 0 c) =COMP= c : Nat ; (b : Nat) (c : Nat) |- (f 0 (succ b) c) =COMP= b : Nat ; End ;", "(number (f (loop 0) (minus 2 5) 4))", "4", None),
    ("a condition that the other side does not look at", LOOP, YES % "(andb (eqNat 1 2) (eqNat (loop 0) 0))", "no", None),
    ("functions as arguments", "Const twice (A : type) (f(x : A) : A) (n : A) |- (twice A (x. (f x)) n) : A ;\n"
     "Computation (A : type) (f(x : A) : A) (n : A) |- (twice A (x. (f x)) n) =COMP= (f (f n)) : A ; End ;", "(twice String (x. (cat x x)) input)", "abc" * 4, None),
    ("strings are joined, and codes above 255 left out", STRINGS, "(join (pack (cons Nat (plus 90 7) (cons Nat 300 (cons Nat 98 (nil Nat))))) (join (implode (explode input)) (join input \"!\")))", "ababcabc!", None),
    ("a constant that is used twice, and one that uses itself", STRINGS + "Const table table : (List Nat) ; Computation table =COMP= (cons Nat 65 (cons Nat 66 (nil Nat))) : (List Nat) ; End ;\n"
     + "Const ones ones : (List Nat) ; Computation ones =COMP= (cons Nat 67 ones) : (List Nat) ; End ;\nConst first (l : (List Nat)) |- (first l) : Nat ;\n"
     "Computation (first (nil Nat)) =COMP= 0 : Nat ; (n : Nat) (l : (List Nat)) |- (first (cons Nat n l)) =COMP= n : Nat ; End ;",
     "(pack (append Nat table (append Nat table (cons Nat (first ones) (nil Nat)))))", "ABABC", None),
    ("numbers below 0 are 0, and every byte is written", "", "(cat (number (minus 3 5)) (cat \"\\n\\\"\" (fromCodes (cons Nat 255 (cons Nat 1 (nil Nat))))))", '0\n"\xff\x01', None),
]


def text_of(defs, term):
    own = theory_files.Files().whole(os.path.join(PROGRAM_DIR, "obt", "std", "decimal.obt"))
    return (own + "\nConst empty empty : String ; Computation empty =COMP= \"\" : String ; End ;\n"
            "Const number (n : Nat) |- (number n) : String ; Computation (n : Nat) |- (number n) =COMP= (fromCodes (decimal n)) : String ; End ;\n" + defs
            + f"\nConst main (input : String) |- (main input) : String ; Computation (input : String) |- (main input) =COMP= {term} : String ; End ;\n")


class TestObtExtractTyped(unittest.TestCase):
    def test_programs_and_reasons(self):
        body = "".join(f"""
          val _ = one ({sml_string(name)}, {sml_string(text_of(defs, term))}) handle e => print ("RESULT|" ^ {sml_string(name)} ^ "|" ^ exnMessage e ^ "|\\n");"""
                       for name, defs, term, _, _ in CASES)
        rc, out, err = run_polyml(LOAD + OURS + f"""
        fun one (name, text) =
          let
            val blocks = ObtTypeChecker.read text
            val rejected = List.mapPartial #problem (ObtTypeChecker.checkBlocks blocks)
            val w = written blocks
            val printed = universal blocks "abc"
            val again = if String.isPrefix "TEXT " w then typed (String.extract (w, 5, NONE)) "abc" else printed
          in print ("RESULT|" ^ name ^ "|" ^ String.concatWith " " (List.map (fn s => "rejected: " ^ s) rejected) ^ String.toString printed ^ "|" ^ String.toString again ^ "|"
                    ^ (if String.isPrefix "ERROR " w then String.extract (w, 6, NONE) else "typed") ^ "|" ^ (if ours text = w then "same" else "differ: " ^ ours text) ^ "\\n") end;
        {body}
        """)
        self.assertEqual(rc, 0, (out + err)[-3000:])
        results = {line.split("|")[1]: line.split("|")[2:] for line in out.splitlines() if line.startswith("RESULT|")}
        for name, _, _, printed, reason in CASES:
            with self.subTest(name):
                shown = "".join(c if c.isprintable() and c not in '"\\' and ord(c) < 128 else {"\n": "\\n", '"': '\\"', "\x01": "\\^A"}.get(c, f"\\{ord(c)}") for c in printed)
                self.assertEqual(results[name], [shown, shown, reason or "typed", "same"], out[-2000:])

    def test_the_fixpoint_and_the_programs_of_the_repository(self):
        """compile.obt, as the program that it writes itself, writes for each file with a main what obt_extract_typed.ML writes."""
        names = ["examples/obt/" + n for n in ("hello", "calculator", "parity", "totals")] + ["program/obt/programs/" + n for n in ("check", "check_after", "compile")]
        names += ["program/obt/checkers/%s_checker" % n for n in ("nbgt", "base", "mktd3", "mktds", "mktd1a", "mktd2")]
        files = theory_files.Files()
        body = "".join(f"\nval _ = compared ({sml_string(n)}, {sml_string(files.whole(os.path.join(REPO_DIR, n + '.obt')))});" for n in names)
        rc, out, err = run_polyml(LOAD + OURS + f"""
        fun compared (name, text) =
          let val w = written (ObtTypeChecker.read text)
          in print ("FILE|" ^ name ^ "|" ^ (if ours text = w then "same" else "differ") ^ "|" ^ (if String.isPrefix "ERROR " w then String.extract (w, 6, NONE) else "typed") ^ "\\n") end;
        {body}""")
        self.assertEqual(rc, 0, (out + err)[-3000:])
        rows = [line.split("|")[1:] for line in out.splitlines() if line.startswith("FILE|")]
        self.assertEqual(rows, [[n, "same", "app: the type Pi" if n.endswith("parity") else "typed"] for n in names])

    def test_the_type_checker_gives_the_same_verdicts(self):
        """The typed program of check.obt gives the text of the verdicts of obt_type_checker.ML."""
        texts = [("wrong %d" % i, t) for i, t in enumerate(["Thm a : Nat", "Type Nat Formation Nat : type ; Introduction 0 : Nat ; End ;\nThm a : Nat := b ;\nThm c : Nat := 0 ;\n", "Thm x : A := \x01 ;"])]
        files = theory_files.Files()
        for name in ("examples/obt/programs", "examples/obt/first_theorems", "examples/obt/symmetry", "program/obt/antt", "program/obt/hiobtt", "program/obt/zfct",
                     "program/obt/std/decimal", "program/obt/std/bool_laws"):
            texts.append((name, files.whole(os.path.join(REPO_DIR, name + ".obt"))))
        program = sml_string(files.whole(os.path.join(REPO_DIR, "program", "obt", "programs", "check.obt")))
        rc, out, err = run_polyml(LOAD + f"""
        val check = typed (String.extract (written (ObtTypeChecker.read {program}), 5, NONE));
        fun line ({{ block, part, kind, problem }} : ObtTypeChecker.Verdict) = String.concatWith "|" [block, part, kind, getOpt (problem, "-")] ^ "\\n";
        fun expected text = String.concat (List.map line (ObtTypeChecker.checkBlocks (ObtTypeChecker.read text)))
          handle ObtTypeChecker.ObtError m => "error: " ^ m ^ "\\n";
        fun compared (name, text) = print ("FILE|" ^ name ^ "|" ^ (if check text = expected text andalso expected text <> "" then "same" else "differ") ^ "\\n");
        val _ = List.app compared [{", ".join(f"({sml_string(n)}, {sml_string(t)})" for n, t in texts)}];
        """)
        self.assertEqual(rc, 0, (out + err)[-3000:])
        self.assertEqual([line for line in out.splitlines() if line.startswith("FILE|")], [f"FILE|{n}|same" for n, _ in texts])

    def test_the_runtime(self):
        """What no program of the other tests looks at: the bits of a byte, the highest first, and a comparison that sees one cell twice."""
        rc, out, err = run_polyml(LOAD + """
        open ObtTypedRuntime;
        fun ofBits (a, b, c, d, e, f, g, h) = List.foldl (fn (x, n) => 2 * n + (case force x of B1 => 1 | B0 => 0)) 0 [a, b, c, d, e, f, g, h];
        val bytes = List.tabulate (256, fn k => ofBits (bits (B k)) = k andalso code (Bits (bits (B k))) = k);
        (* a list whose tail is one cell in both; no end of it is ever looked at *)
        val shared : Nat List Th = delay (fn () => raise Stuck "looked at");
        val same = same_List (same_Nat ()) (Cons (Now 1, shared), Cons (Now 1, shared));
        val _ = print ("RESULT " ^ String.concatWith " " (List.map Bool.toString [List.all (fn b => b) bytes, same]) ^ "\\n");
        """)
        self.assertEqual(rc, 0, out + err)
        self.assertIn("RESULT true true", out)

    def test_the_runtime_is_chosen_by_the_text(self):
        for text, run in (("structure X = struct\n  open ObtTypedRuntime\nend", "ObtTypedRuntime.run"), ("structure X = struct\n  open ObtRuntime\nend", "ObtConsole.run")):
            self.assertTrue(program_with_runtime(text)[1].startswith(run))


if __name__ == "__main__":
    unittest.main()
