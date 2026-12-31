#!/usr/bin/env python3
"""The type checker written as a theory file (program/obt/obt_type_checker.obt), extracted as a program, gives
the same answers as obt_type_checker.ML: on random terms (occurs, same, subst), and on every .obt file
directly in program/obt, program/obt/std and examples/obt and texts with errors (the tokens and the blocks that read gives, or the error)."""

import os
import subprocess
import sys
import tempfile
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, REPO_DIR)
from tools import theory_files  # noqa: E402
OBT_DIR = os.path.join(REPO_DIR, "program", "obt")

PRELUDE = r"""
PolyML.use "OBT_DIR/obt_type_checker.ML";
PolyML.use "OBT_DIR/obt_runtime.ML";
PolyML.use "OBT_DIR/obt_extract.ML";
val text = let val f = TextIO.openIn "OBT_DIR/obt_type_checker.obt" in TextIO.inputAll f before TextIO.closeIn f end;
val blocks = ObtTypeChecker.read text;
val rejected = List.filter (fn v => isSome (#problem v)) (ObtTypeChecker.checkBlocks blocks);
val _ = print ("REJECTED=" ^ Int.toString (length rejected) ^ "\n");
val code = ObtExtract.program "Self" blocks [];
val out = TextIO.openOut "TMP/self.sml";
val _ = (TextIO.output (out, code); TextIO.closeOut out);
PolyML.use "TMP/self.sml";

open ObtRuntime;
structure T = ObtTypeChecker;
fun c0 s = C (s, []);
fun ty s = now (c0 s);
val nameT = ty "String";
fun list (t : Th) (xs : V list) : V =
  List.foldr (fn (x, acc) => C ("cons", [t, now x, now acc])) (C ("nil", [t])) xs;
fun name (s : string) : V = S s;
fun tm (T.Var x) = C ("var", [now (name x)])
  | tm (T.Sym (f, args)) = C ("sym", [now (name f), now (list (ty "Arg") (List.map arg args))])
  | tm (T.Meta (m, ts)) = C ("meta", [now (name m), now (list (ty "Tm") (List.map tm ts))])
  | tm (T.Par (m, ts)) = C ("par", [now (name m), now (list (ty "Tm") (List.map tm ts))])
and arg (xs, t) = C ("arg", [now (list nameT (List.map name xs)), now (tm t)]);

fun items (v : V) : V list =
  case v of C ("cons", [_, h, t]) => force h :: items (force t) | _ => [];
(* the text of a string, whose bytes are computed *)
fun codeName (S s) = s
  | codeName (C ("implode", [l])) =
      String.implode (List.map (fn u => case byteCode (now u) of SOME k => chr k | NONE => raise Fail (show u)) (items (force l)))
  | codeName v = raise Fail ("not a string: " ^ show v);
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
(* rename the bound names of a term: same, by obt_type_checker.ML, is true of the result *)
fun renamed (T.Sym (f, args)) =
      T.Sym (f, List.map (fn (xs, t) => let val ys = List.map (fn x => x ^ "q") xs
                                         in (ys, T.subst (ListPair.zip (xs, List.map T.Var ys)) (renamed t)) end) args)
  | renamed (T.Meta (m, ts)) = T.Meta (m, List.map renamed ts)
  | renamed (T.Par (m, ts)) = T.Par (m, List.map renamed ts)
  | renamed t = t;

(* terms with the forms that show writes in their own way *)
fun num 0 = T.Sym ("0", []) | num k = T.Sym ("succ", [([], num (k - 1))]);
fun rich 0 = (case rand 3 of 0 => T.Var (pick names) | 1 => num (rand 12) | _ => T.Sym (pick ["c", "0"], []))
  | rich d =
      case rand 8 of
          0 => T.Var (pick names)
        | 1 => num (rand 12)
        | 2 => T.Meta (pick ["m", "n"], List.tabulate (rand 3, fn _ => rich (d - 1)))
        | 3 => T.Par ("p", List.tabulate (rand 2, fn _ => rich (d - 1)))
        | 4 => T.Sym ("app", [([], rich (d - 1)), ([], rich (d - 1))])
        | 5 => T.Sym (pick ["Sigma", "fn", "Pi", "app", "W", "M"], [([], rich (d - 1)), ([pick names], rich (d - 1))])
        | 6 => T.Sym ("succ", [([], rich (d - 1))])
        | _ => T.Sym (pick ["f", "app"], List.tabulate (rand 3, fn _ => (List.tabulate (rand 3, fn _ => pick names), rich (d - 1))));
val st0 = now (C ("st", [now (N 0), now (N 100000), now (C ("nil", [ty "Inferred"]))]));
val answer = now (L (2, fn [a, _] => C ("ansTm", [a]) | _ => raise Fail "k"));
val failed = now (L (2, fn [e, _] => C ("ansErr", [e]) | _ => raise Fail "h"));
val namesT = now (C ("List", [nameT]));
val entryT = now (C ("Prod", [namesT, ty "Tm"]));
fun solution sol =
  list (now (C ("Prod", [nameT, entryT]))) (List.map (fn (m, (xs, u)) =>
    C ("pair", [nameT, entryT, now (name m), now (C ("pair", [namesT, ty "Tm", now (list nameT (List.map name xs)), now (tm u)]))])) sol);
fun instantiated sol t =
  case Self.s_instantiate [now (solution sol), now (tm t), st0, answer, failed] of
      C ("ansTm", [r]) => SOME (back (force r))
    | C ("ansErr", [e]) => (case force e of C ("unsolved", _) => NONE | v => raise Fail (show v))
    | v => raise Fail (show v);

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
    if not (T.same sub (T.subst s t)) then differ "subst" t else ();
    let val r = rich 4
    in if codeName (Self.s_show [now (tm r)]) <> T.show r then differ "show" r else () end;
    let
      val sol = [("m", (["y", "z"], term 2))] @ (if rand 2 = 0 then [("n", (["x"], term 2))] else [])
      val theirs = SOME (T.instantiate sol t) handle T.Unsolved _ => NONE
    in
      case (instantiated sol t, theirs) of
          (SOME a, SOME b) => if T.same a b then () else differ "instantiate" t
        | (NONE, NONE) => ()
        | _ => differ "instantiate" t
    end
  end;
val _ = List.app (fn _ => one ()) (List.tabulate (300, fn i => i));
val _ = print ("CASES=" ^ Int.toString (!counts) ^ " DIFFERENT=" ^ Int.toString (!bad) ^ "\n");
"""


def whole_files():
    """The theory files of program/obt, its library and examples/obt, each as one text without `use` lines.
    [WHY] The type checker and the extractor read one text; a text with a `use` line is only a syntax error to them."""
    out = os.path.join(REPO_DIR, "build", "obt_whole_files")
    os.makedirs(out, exist_ok=True)
    found = []
    for folder in (OBT_DIR, os.path.join(OBT_DIR, "std"), os.path.join(REPO_DIR, "examples", "obt")):
        for name in sorted(n for n in os.listdir(folder) if n.endswith(".obt")):
            path, target = os.path.join(folder, name), os.path.join(out, name)
            assert target not in found, f"two theory files are called {name}"
            part = f"{target}.{os.getpid()}"
            with open(part, "w", encoding="utf-8") as f:
                f.write(theory_files.Files().whole(path))
            os.replace(part, target)
            found.append(target)
    return found


TEXTS = r"""
datatype 'a outcome = Value of 'a | Raised of exn;
fun same (Value a, Value b) = a = b
  | same (Raised (T.ObtError m), Raised (T.ObtError n)) = m = n
  | same _ = false;
fun message (Raised (T.ObtError m)) = " [" ^ m ^ "]" | message _ = "";
(* names of the reader are written as they are: x%1 is three characters *)
val pname = codeName;
fun ptm (v : V) : T.Tm =
  case v of
      C ("var", [x]) => T.Var (pname (force x))
    | C ("sym", [f, a]) => T.Sym (pname (force f), List.map parg (items (force a)))
    | C ("meta", [m, ts]) => T.Meta (pname (force m), List.map ptm (items (force ts)))
    | C ("par", [m, ts]) => T.Par (pname (force m), List.map ptm (items (force ts)))
    | _ => raise Fail ("not a term: " ^ show v)
and parg (C ("arg", [xs, t])) = (List.map pname (items (force xs)), ptm (force t))
  | parg v = raise Fail ("not an argument: " ^ show v);
fun pair f g (C ("pair", [_, _, a, b])) = (f (force a), g (force b))
  | pair _ _ v = raise Fail (show v);
fun opt (C ("none", _)) = NONE
  | opt (C ("some", [_, x])) = SOME (ptm (force x))
  | opt v = raise Fail (show v);
fun premise (C ("premise", [n, ps, a])) =
      { name = pname (force n), params = List.map (pair pname ptm) (items (force ps)), ty = ptm (force a) }
  | premise v = raise Fail (show v);
fun rule (C ("rule", [ps, t, ot, a])) : T.Rule =
      { premises = List.map premise (items (force ps)), subject = ptm (force t), other = opt (force ot), ty = ptm (force a) }
  | rule v = raise Fail (show v);
fun premises v = List.map premise (items (force v));
fun block (C ("typeBlock", [n, ss])) = T.TypeBlock (pname (force n), List.map (pair pname (List.map rule o items)) (items (force ss)))
  | block (C ("constBlock", [tys, cs])) = T.ConstBlock (List.map (pair pname rule) (items (force tys)), List.map rule (items (force cs)))
  | block (C ("axiomBlock", [n, ps, st])) = T.AxiomBlock (pname (force n), premises ps, ptm (force st))
  | block (C ("theoremBlock", [n, st, pf])) = T.TheoremBlock (pname (force n), ptm (force st), ptm (force pf))
  | block (C ("schemaBlock", [n, ps, st, pf])) = T.SchemaBlock (pname (force n), premises ps, ptm (force st), ptm (force pf))
  | block (C ("abbrevBlock", [w, n, ps, ty, body])) =
      T.AbbrevBlock (pname (force w), pname (force n), premises ps, opt (force ty), ptm (force body))
  | block v = raise Fail ("not a block: " ^ show v);
fun token (C ("tword", [w])) = T.Word (pname (force w))
  | token (C ("tnum", [k])) = (case force k of N k => T.Num k | v => raise Fail (show v))
  | token (C ("tmark", [m])) = T.Mark (pname (force m))
  | token v = raise Fail (show v);
fun result f (C ("ok", [_, x])) = Value (f (force x))
  | result _ (C ("err", [_, m])) = Raised (T.ObtError (pname (force m)))
  | result _ v = raise Fail (show v);
fun tokens v = List.map (fn C ("pair", [_, _, t, n]) => (token (force t), (case force n of N k => IntInf.toInt k | _ => ~1))
                          | v => raise Fail (show v)) (items v);
(* the text is tokenized once: the tokens are compared, then the blocks read from them *)
fun check (label, text) =
  let
    val toks = Self.s_tokenize [now (name text)]
    val theirTokens = Value (T.tokenize text) handle e => Raised e
    val ourTokens = result tokens toks
    val theirBlocks = Value (T.read text) handle e => Raised e
    val ourBlocks = result (List.map block o items) (Self.s_readTokens [now (list (ty "String") []), now toks])
  in
    if not (same (ourTokens, theirTokens)) then print ("DIFFER tokens " ^ label ^ message ourTokens ^ message theirTokens ^ "\n")
    else if not (same (ourBlocks, theirBlocks)) then print ("DIFFER blocks " ^ label ^ message ourBlocks ^ message theirBlocks ^ "\n")
    else print ("AGREE " ^ label ^ "\n")
  end;
fun file path = let val f = TextIO.openIn path in TextIO.inputAll f before TextIO.closeIn f end;
val _ = List.app (fn path => check (path, file path)) [FILES];
val _ = List.app check [ERRORS];
"""

STAGE1 = r"""
fun verdict (C ("verdict", [b, p, k, pr])) =
      { block = pname (force b), part = pname (force p), kind = pname (force k),
        problem = (case force pr of C ("some", [_, m]) => SOME (pname (force m)) | _ => NONE) } : T.Verdict
  | verdict v = raise Fail (show v);
fun line ({ block, part, kind, problem } : T.Verdict) =
  block ^ "|" ^ part ^ "|" ^ kind ^ "|" ^ (case problem of SOME m => m | NONE => "-");
(* the verdicts of the extracted checker on a file: it reads the text and checks the blocks *)
fun ours text =
  case Self.s_read [now (name text)] of
      C ("ok", [_, bs]) =>
        (case Self.s_checkBlocks [bs] of
             C ("ansVerdicts", [vs]) => List.map (line o verdict) (items (force vs))
           | v => ["ANSWER " ^ show v])
    | v => ["READ " ^ show v];
fun stage1 path =
  let
    val text = let val f = TextIO.openIn path in TextIO.inputAll f before TextIO.closeIn f end
    val theirs = List.map line (T.checkBlocks (T.read text))
    val mine = ours text
    fun first (a :: x, b :: y) = if a = b then first (x, y) else " ours: " ^ a ^ " theirs: " ^ b
      | first _ = " different numbers of verdicts"
  in
    if mine = theirs then print ("SAME " ^ path ^ "\n") else print ("DIFFER " ^ path ^ first (mine, theirs) ^ "\n")
  end;
fun stageText (label, text) =
  let val theirs = List.map line (T.checkBlocks (T.read text))
  in if ours text = theirs then print ("SAME " ^ label ^ "\n") else print ("DIFFER " ^ label ^ "\n") end;
val _ = List.app stage1 [FILES];
val _ = List.app stageText [TEXTS];
"""


# theories with faults, after BASE: one for each kind of message of checkBlocks in obt_type_checker.ML
BASE = ('Type Nat Formation Nat : type ; Introduction 0 : Nat ; (n : Nat) |- (succ n) : Nat ; End ; '
        'Type Bool Formation Bool : type ; Introduction true : Bool ; false : Bool ; End ; '
        'Type Id (A : type) Formation (x : A) (y : A) |- (Id A x y) : type ; Introduction (x : A) |- (refl x) : (Id A x x) ; End ; ')
CHECK_ERRORS = [
    # a definition with its own name in the body, or of a name that has a rule or a proof already
    'abbrevTerm n : Nat := (succ n) ;',
    'abbrevTerm f (x : Nat) : Nat := (succ (f x)) ;',
    'abbrevType T := (Pi (x : T) -> Nat) ;',
    'abbrevTerm k : Nat := 0 ; abbrevTerm k : Nat := (succ 0) ;',
    'Const c (x : Nat) |- (c x) : Nat ; End ; abbrevTerm c (x : Nat) : Nat := 0 ;',
    'Thm a : Nat := 0 ; abbrevTerm a : Nat := 0 ;',
    # `type` as a name, a rule that uses an undeclared name, a second proof with the same name
    'abbrevType type := Nat ;',
    'Thm type : Nat := 0 ;',
    'Const type type : Nat ; End ;',
    'Thm a : Nat := 0 ; Const type (x : Nat) |- (type x) : Nat ; End ;',
    'Type G Formation G : type ; Introduction (g foo) : G ; End ; abbrevTerm foo : Nat := 0 ;',
    'Type G Formation G : type ; Introduction (g (x. (h x foo))) : G ; End ; abbrevTerm foo : Nat := 0 ;',
    'Type G Formation G : type ; Introduction (g foo) : G ; End ; Thm foo : Nat := 0 ;',
    'Thm foo : Nat := 0 ; Type G Formation G : type ; Introduction (g foo) : G ; (k (k 0)) : G ; End ;',
    'Thm a : Nat := 0 ; abbrevPrf a : Bool := true ;',
    'Type T Introduction t : T ; End ;',
    # a second Type block for a declared type, a constructor of two types, and an equation of a Type block about an earlier symbol
    'Type Nat Formation Nat : type ; Introduction other : Nat ; End ; Thm x : Nat := other ;',
    'Type T Formation T : type ; Introduction true : T ; t : T ; End ; Thm x : T := t ;',
    'Const k k : Nat ; End ; Type T Formation T : type ; Introduction t : T ; Computation k =COMP= 0 : Nat ; End ; Thm x : (Id Nat k 0) := (refl 0) ;',
    'Thm a : Nat := true ;',
    'Thm a : Nat := x ;',
    'Thm a : true := 0 ;',
    'Thm a : Nat := Nat ;',
    'Const f (n : Nat) |- (f n) : Nat ; End ; Const f (n : Nat) |- (f n) : Nat ; End ;',
    'Const g (n : Nat) |- (succ n) : Nat ; End ;',
    'Const h h : type ; End ;',
    'Const f (n : Nat) |- (f n) : Nat ; Computation (n : Nat) |- (succ n) =COMP= n : Nat ; End ;',
    'Const f (n : Nat) |- (f n) : Nat ; Computation (n : Nat) (m : Nat) |- (f n) =COMP= m : Nat ; End ;',
    'Thm a : Nat := 0 ; Const a a : Nat ; End ;',
    'Thm a : Nat := 0 ; Type T Formation T : type ; Introduction (a) : T ; End ;',
    'Axm s (n : Nat) : Nat ; Thm b : Nat := (s true) ;',
    'Const f (n : Nat) (n : Nat) |- (f n n) : Nat ; End ;',
    'abbrevTerm z : type := Nat ;',
    'abbrevFm q := 0 ;',
    'Type U Formation U : type ; Elimination (B : Nat) (A : U) |- A : type ; End ;',
    'Type V Formation V : type ; Introduction (B : Nat) (A : V) |- A : Nat ; End ;',
    'Const f (n : Nat) |- (f n) : Nat ; Computation (n : Nat) |- (f n) =COMP= true : Nat ; End ;',
    'Thm d : (Id Nat 0 (succ 0)) := (refl 0) ;',
    'Const loop (n : Nat) |- (loop n) : Nat ; Computation (n : Nat) |- (loop n) =COMP= (loop (succ n)) : Nat ; End ; Thm x : (Id Nat (loop 0) 0) := (refl 0) ;',
    'Thm a : (Id Nat 0 0) := (refl true) ;',
    'Const c (A : type) (x : A) |- (c A x) : A ; End ; Thm a : Nat := (c Bool true) ;',
    'Thm a : (Id Nat) := 0 ;',
    # a name like LaTeX is for variables and premises
    r'Const f (\Gamma : Nat) (A_{12} : Nat) |- (f \Gamma A_{12}) : Nat ; End ; Thm a : (Pi (\pi_0 : Nat) -> Nat) := (fn (x : Nat) => x) ;',
    r'Const \Gamma \Gamma : Nat ; End ;', r'Thm A_{12} : Nat := 0 ;', r'abbrevTerm \Gamma_1 (x : Nat) : Nat := x ;',
    r'Thm a : Nat := \Gamma ; discouraged a : weaker use b ;',
]


# texts with errors: of the tokenizer, and one for each message of read in obt_type_checker.ML
ERRORS = [
    # a numeral above 100000 is refused, however long it is
    'Thm big : Nat := 100001 ;',
    'Thm big : Nat := 9999999999999999999999999999999999999999 ;',
    "Thm a : b := c ;\n\n x = y",
    "a\n#c\n$",
    "x2 12 0 007 a_b' =COMP= |- -> => :=",
    "=COM",
    "",
    "Thm a : b := c ; Thm a : b := c ;",
    "Thm a : (f x. x. y) := c ;",
    "Thm a : (f (x. x. y)) := c ;",
    "Type T (B (x : A) : type) Formation (T B) : B ; End ;",
    "Type T (B (x : A) (y : A) : type) Formation (B x) : type ; End ;",
    "Type T Formation (T) =COMP= (T) : type ; End ;",
    "Type T Computation (T) : type ; End ;",
    "Const f (f) =COMP= (f) : A ; End ;",
    "Const f (f) : A ; Computation (f) : A ; End ;",
    "Schema s : a := b ;",
    "Thm a : (Pi (x : A) ~ B) := c ;",
    "Thm a : (Pi (x : A) ; B) := c ;",
    "Thm a : (W (x : A) | (M (y : B) | C)) := c ;",
    "Thm a : (W (x : A) * B) := c ;",
    "Thm a : (M (x : A) -> B) := c ;",
    "Thm a : (Sigma (x : A) | B) := c ;",
    "Thm a : (Pi (x : A) | - B) := c ;",
    "Type T (B (x : A) : type) Formation (B (y. y)) : type ; End ;",
    "foo bar ;",
    "Thm a : b := c",
    "Thm a : ( := c ;",
    "Thm : b := c ;",
    "( a",
    "Thm a : b := c ; 12",
    'Thm a : "ab := c ;',
    'Thm a : "a\\q" := c ;',
    'Thm a : "a\\"b\\n" := c ;',
    # names of variables like LaTeX (DisplayName), and what is no such name
    r"x \Gamma \Gamma_1 \Gamma_{12} A_{ij} t_{prog} A_{1} \omega_0 a\pi(\eta.\zeta)",
    *["\n" + n for n in (r"\Foo", r"\Gamma_{1}", r"\Gamma_12", r"\omega", "Ab_{ij}", "2_{a}", "A_{}", "A_{i", "A_{i j}", "A_{ij}b", "A_{ij}_1",
                         "A_{i_j}", r"\Gamma'", r"\Gammax", "\\", "A{i}", "A_1{", "}")],
    # labels: they are read and give no block
    "discouraged a : demonstration ; Thm b : c := d ; discouraged b : bad-definition use a allowed c d ;",
    "discouraged a : weaker use (b) ;",
    "discouraged a demonstration ;",
    "discouraged a : weaker",
    "Axm a : b ; checked a : MKTD3 axioms a ; Thm c : b := a ; checked c : MKTD3 ;",
    "checked a : MKTD3 axioms (a) ;",
    "checked a MKTD3 ;",
]


def run(body: str, timeout: int = 110) -> str:
    with tempfile.TemporaryDirectory() as tmp:
        script = (PRELUDE + body).replace("OBT_DIR", OBT_DIR).replace("TMP", tmp)
        res = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "3300"], input=script, capture_output=True,
                             text=True, timeout=timeout)
    return res.stdout + res.stderr


class TestObtTypeCheckerObt(unittest.TestCase):
    def test_terms_agree_with_obt_type_checker_ml(self):
        out = run(TERMS)
        self.assertIn("REJECTED=0", out, out)
        self.assertIn("CASES=300 DIFFERENT=0", out, out)

    def test_tokens_and_blocks_agree_with_obt_type_checker_ml(self):
        files = whole_files()
        errors = ", ".join('("error %d", "%s")' % (i, e.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n"))
                           for i, e in enumerate(ERRORS))
        out = run(TEXTS.replace("FILES", ", ".join('"%s"' % f for f in files)).replace("ERRORS", errors))
        self.assertEqual(out.count("AGREE"), len(files) + len(ERRORS), out)
        self.assertNotIn("DIFFER", out, out)


if __name__ == "__main__":
    unittest.main()
