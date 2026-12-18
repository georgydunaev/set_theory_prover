#!/usr/bin/env python3
"""The checker written as a theory file (program/obt/obt_checker.obt), extracted as a program, gives
the same answers as obt_checker.ML on random terms (occurs, same, subst)."""

import os
import subprocess
import tempfile
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
OBT_DIR = os.path.join(REPO_DIR, "program", "obt")

PRELUDE = r"""
PolyML.use "OBT_DIR/obt_checker.ML";
PolyML.use "OBT_DIR/obt_runtime.ML";
PolyML.use "OBT_DIR/obt_extract.ML";
val text = let val f = TextIO.openIn "OBT_DIR/obt_checker.obt" in TextIO.inputAll f before TextIO.closeIn f end;
val blocks = ObtChecker.read text;
val rejected = List.filter (fn v => isSome (#problem v)) (ObtChecker.checkBlocks blocks);
val _ = print ("REJECTED=" ^ Int.toString (length rejected) ^ "\n");
val code = ObtExtract.program "Self" blocks [];
val out = TextIO.openOut "TMP/self.sml";
val _ = (TextIO.output (out, code); TextIO.closeOut out);
PolyML.use "TMP/self.sml";

open ObtRuntime;
structure T = ObtChecker;
fun c0 s = C (s, []);
fun ty s = now (c0 s);
val natT = ty "Nat";
val nameT = now (C ("List", [natT]));
fun list (t : Th) (xs : V list) : V =
  List.foldr (fn (x, acc) => C ("cons", [t, now x, now acc])) (C ("nil", [t])) xs;
fun name (s : string) : V = list natT (List.map (fn c => N (IntInf.fromInt (ord c))) (explode s));
fun tm (T.Var x) = C ("var", [now (name x)])
  | tm (T.Sym (f, args)) = C ("sym", [now (name f), now (list (ty "Arg") (List.map arg args))])
  | tm (T.Meta (m, ts)) = C ("meta", [now (name m), now (list (ty "Tm") (List.map tm ts))])
  | tm (T.Par (m, ts)) = C ("par", [now (name m), now (list (ty "Tm") (List.map tm ts))])
and arg (xs, t) = C ("arg", [now (list nameT (List.map name xs)), now (tm t)]);

fun items (v : V) : V list =
  case v of C ("cons", [_, h, t]) => force h :: items (force t) | _ => [];
fun codeName (v : V) : string =
  let fun go [] = []
        | go (N 37 :: N k :: rest) = "%" :: IntInf.toString k :: go rest
        | go (N k :: rest) = str (chr (IntInf.toInt k)) :: go rest
        | go _ = raise Fail "name"
  in String.concat (go (items v)) end;
fun back (v : V) : T.Tm =
  case v of
      C ("var", [x]) => T.Var (codeName (force x))
    | C ("sym", [f, a]) => T.Sym (codeName (force f), List.map backArg (items (force a)))
    | C ("meta", [m, ts]) => T.Meta (codeName (force m), List.map back (items (force ts)))
    | C ("par", [m, ts]) => T.Par (codeName (force m), List.map back (items (force ts)))
    | _ => raise Fail ("not a term: " ^ show v)
and backArg (C ("arg", [xs, t])) = (List.map codeName (items (force xs)), back (force t))
  | backArg v = raise Fail ("not an argument: " ^ show v);
fun bool (C ("true", [])) = true | bool (C ("false", [])) = false | bool v = raise Fail (show v);
"""

TERMS = r"""

(* random terms *)
val seed = ref 12345;
fun rand n = (seed := (!seed * 1103515245 + 12345) mod 2147483648; (!seed div 65536) mod n);
fun pick xs = List.nth (xs, rand (length xs));
val names = ["x", "y", "z", "w"];
fun term 0 = T.Var (pick names)
  | term d =
      case rand 5 of
          0 => T.Var (pick names)
        | 1 => T.Meta (pick ["m", "n"], List.tabulate (rand 3, fn _ => term (d - 1)))
        | 2 => T.Par (pick ["p"], List.tabulate (rand 2, fn _ => term (d - 1)))
        | _ => T.Sym (pick ["f", "g"], List.tabulate (rand 3, fn _ => (List.tabulate (rand 3, fn _ => pick names), term (d - 1))));
(* rename the bound names of a term: same, by obt_checker.ML, is true of the result *)
fun renamed (T.Sym (f, args)) =
      T.Sym (f, List.map (fn (xs, t) => let val ys = List.map (fn x => x ^ "q") xs
                                         in (ys, T.subst (ListPair.zip (xs, List.map T.Var ys)) (renamed t)) end) args)
  | renamed (T.Meta (m, ts)) = T.Meta (m, List.map renamed ts)
  | renamed (T.Par (m, ts)) = T.Par (m, List.map renamed ts)
  | renamed t = t;

val bad = ref 0;
fun differ what t = (bad := !bad + 1; if !bad < 5 then print ("DIFFER " ^ what ^ " " ^ T.show t ^ "\n") else ());
val counts = ref 0;
fun one () =
  let
    val t = term 4
    val u = if rand 2 = 0 then renamed t else term 4
    val x = pick names
    val s = [(pick names, term 2), (pick names, term 1)]
    val sv = list (now (C ("Prod", [nameT, ty "Tm"])))
                  (List.map (fn (y, w) => C ("pair", [nameT, ty "Tm", now (name y), now (tm w)])) s)
    val occ = bool (Self.s_occurs [now (name x), now (tm t)])
    val sm = bool (Self.s_same [now (tm t), now (tm u)])
    val sub = case Self.s_subst [now sv, now (N 0), now (tm t)] of
                  C ("pair", [_, _, r, _]) => back (force r)
                | v => raise Fail (show v)
  in
    counts := !counts + 1;
    if occ <> T.occurs x t then differ "occurs" t else ();
    if sm <> T.same t u then differ "same" t else ();
    if not (T.same sub (T.subst s t)) then differ "subst" t else ()
  end;
val _ = List.app (fn _ => one ()) (List.tabulate (300, fn i => i));
val _ = print ("CASES=" ^ Int.toString (!counts) ^ " DIFFERENT=" ^ Int.toString (!bad) ^ "\n");
"""


TOKENS = r"""
datatype 'a outcome = Value of 'a | Raised of exn;
fun token (C ("tword", [w])) = T.Word (codeName (force w))
  | token (C ("tnum", [k])) = (case force k of N k => T.Num (IntInf.toInt k) | v => raise Fail (show v))
  | token (C ("tmark", [m])) = T.Mark (codeName (force m))
  | token v = raise Fail (show v);
fun ours text =
  case Self.s_tokenize [now (name text)] of
      C ("ok", [_, ts]) => Value (List.map (fn C ("pair", [_, _, t, n]) => (token (force t), (case force n of N k => IntInf.toInt k | _ => ~1))
                                                    | v => raise Fail (show v)) (items (force ts)))
    | C ("err", [_, m]) => Raised (T.ObtError (codeName (force m)))
    | v => raise Fail (show v);
fun theirs text = Value (T.tokenize text) handle e => Raised e;
fun agree (Value a, Value b) = a = b
  | agree (Raised (T.ObtError m), Raised (T.ObtError n)) = m = n
  | agree _ = false;
fun check (label, text) =
  if agree (ours text, theirs text) then print ("AGREE " ^ label ^ "\n") else print ("DIFFER " ^ label ^ "\n");
fun file path = let val f = TextIO.openIn path in TextIO.inputAll f before TextIO.closeIn f end;
val _ = List.app (fn path => check (path, file path)) [FILES];
val _ = List.app check [("error", "Thm a : b := c ;\n\n x = y"), ("error2", "a\n#c\n$"), ("numbers", "x2 12 0 007 a_b' =COMP= |- -> => :="),
                        ("partial", "=COM"), ("empty", "")];
"""


def run(body: str) -> str:
    with tempfile.TemporaryDirectory() as tmp:
        script = (PRELUDE + body).replace("OBT_DIR", OBT_DIR).replace("TMP", tmp)
        res = subprocess.run(["poly", "-q", "--maxheap", "3300"], input=script, capture_output=True,
                             text=True, timeout=110)
    return res.stdout + res.stderr


class TestObtCheckerObt(unittest.TestCase):
    def test_terms_agree_with_obt_checker_ml(self):
        out = run(TERMS)
        self.assertIn("REJECTED=0", out, out)
        self.assertIn("CASES=300 DIFFERENT=0", out, out)

    def test_tokens_agree_with_obt_checker_ml(self):
        files = sorted(os.path.join(d, f) for d in (OBT_DIR, os.path.join(REPO_DIR, "examples", "obt"))
                       for f in os.listdir(d) if f.endswith(".obt"))
        out = run(TOKENS.replace("FILES", ", ".join('"%s"' % f for f in files)))
        self.assertEqual(out.count("AGREE"), len(files) + 5, out)
        self.assertNotIn("DIFFER", out, out)


if __name__ == "__main__":
    unittest.main()
