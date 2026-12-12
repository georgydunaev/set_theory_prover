#!/usr/bin/env python3
"""Generate formal/rocq/TypeTheory.v and formal/lean/ObeliskModels/TypeTheory.lean from one spec.

[WHY] The two files model the same family Tm of program/types/typetheory.ML; writing the
constructors once (SPEC below) keeps them in step, and lets the per-constructor functions
(occurs) be generated instead of written twice by hand.

Spec syntax, one constructor per line:  Name {params} arg:Type ... : Sort
  params  n (a level), s (a sort), k (a ColKind)
  Type    Tm[S] | Name | String | Bool | Nat | Char
  Sort S  [*][n:|n+1:] ^...^ atom,  where * is SList, n: is "up n", ^ is SExpr (one metalevel
          up), atom is a base sort (Fm, Cls, ...), s (the sort parameter) or k (col k).
Usage: python3 formal/gen_typetheory.py [--check]
  --check  compare the spec with the constructors of typetheory.ML instead of writing files
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))

BASE = [
    ("Unit", "SML Unit"), ("Bool", "SML Bool"), ("Char", "SML Char"), ("Nat", "SML Nat_t"),
    ("Str", "SML String"), ("Var", "variables (SML Variable_t)"),
    ("Fm", "formulas (SML Truth)"), ("Bnd", "typed binders (x : T). phi (SML Fm_TyBound_t)"),
    ("Cls", "class terms"), ("LO", "large objects"), ("SO", "small objects"),
    ("Fam", "class families"), ("Huge", "large types (SML Huge_Col)"),
    ("Small", "small types (SML Small_Col)"), ("Stmt", "statements (sequents)"),
    ("Ctx", "contexts"), ("Theory", "theories"), ("Prf", "proof certificates"),
    ("Restr", "restrictions (substitution entries)"),
]

SPEC = """
-- sion: variables and delayed computations, at every sort
EVar {s} x:Name : s
EAnti {s} e:Tm[^s] : s
EEval {s} e:Tm[^s] : s
ESubst {s} e:Tm[s] t:Tm[LO] x:Tm[Var] : s  -- e(|t/x|)
ELet {s} e:Tm[s] t:Tm[LO] x:Tm[Var] : s  -- let x = t in e
EIf {s} c:Tm[Fm] a:Tm[s] b:Tm[s] : s
ELOS {s} v:Tm[LO] : s
-- expre: quotation, one metalevel up
HQuote {s} e:Tm[s] : ^s
HSubst {s} e:Tm[^s] t:Tm[^LO] x:Tm[^Var] : ^s
-- lists (SML 'A List), so that no constructor nests Tm inside another inductive type
LNil {s} : *s
LCons {s} h:Tm[s] t:Tm[*s] : *s
-- constants
KUnit : Unit
KBool b:Bool : Bool
KChar c:Char : Char
KZ : Nat
KS m:Tm[Nat] : Nat
KStr str:String : Str
KName x:Name : Var
-- the typed binder (x : T). phi, at every level n
Bnd {n} x:Tm[n:Var] ty:Tm[n:Huge] body:Tm[n:Fm] : n:Bnd
-- formulas (SML Truth_p)
TBot : Fm
TTop : Fm
TNeg a:Tm[Fm] : Fm
TImpl a:Tm[Fm] b:Tm[Fm] : Fm
TIff a:Tm[Fm] b:Tm[Fm] : Fm
TAnd a:Tm[Fm] b:Tm[Fm] : Fm
TOr a:Tm[Fm] b:Tm[Fm] : Fm
TFora bnd:Tm[Bnd] : Fm
TExis bnd:Tm[Bnd] : Fm
TIn a:Tm[Cls] b:Tm[Cls] : Fm
TSymbol f:String isInfix:Bool args:Tm[*LO] : Fm
TBinder f:String bnd:Tm[Bnd] : Fm
THolds st:Tm[Stmt] : Fm
TFFI where_in:Tm[^LO] with_what:Tm[^LO] instead_of:Tm[^Var] : Fm  -- with_what is free for instead_of in where_in
TIFV x:Tm[^Var] where_in:Tm[^LO] : Fm  -- x is free in where_in
TCtxIFV x:Tm[^Var] ctx:Tm[LO] : Fm
-- class terms (SML Class_p)
CSymbol f:String isInfix:Bool args:Tm[*LO] : Cls
CBinder f:String bnd:Tm[Bnd] : Cls
CKappa bnd:Tm[Bnd] : Cls
CEps bnd:Tm[Bnd] : Cls
CEpsClass bnd:Tm[Bnd] : Cls
CEnc v:Tm[LO] : Cls
CFV t:Tm[^LO] : Cls
CCtxFV g:Tm[Ctx] : Cls
-- large objects (SML Large_Obj_p) at every level n: n = 0 Large_Obj, n = 1 Large_Term
VFamily {n} f:Tm[n:Fam] : n:LO
VClass {n} c:Tm[n:Cls] : n:LO
VClassExpression {n} c:Tm[n+1:Cls] : n:LO
VTruthExpression {n} a:Tm[n+1:Fm] : n:LO
VSmallObj {n} o:Tm[n:SO] : n:LO
VTruth {n} a:Tm[n:Fm] : n:LO
VDec {n} c:Tm[n:Cls] ty:Tm[n:Huge] : n:LO
-- small objects (SML Small_Obj_p) at every level n: n = 0 Small_Obj, n = 1 Small_Term
SDUnit {n} u:Tm[n:Unit] : n:SO
SDBool {n} b:Tm[n:Bool] : n:SO
SDString {n} str:Tm[n:Str] : n:SO
SDCtx {n} g:Tm[n:Ctx] : n:SO
SDPrf {n} p:Tm[n:Prf] : n:SO
SDRestr {n} r:Tm[n:Restr] : n:SO
SDStmt {n} st:Tm[n:Stmt] : n:SO
SDTheory {n} th:Tm[n:Theory] : n:SO
SDSmallCol {n} c:Tm[n:Small] : n:SO
SDExpression {n} v:Tm[n:LO] : n:SO
SDDec {n} c:Tm[n:Cls] ty:Tm[n:Small] : n:SO
-- class families
FId : Fam
-- large types (SML Huge_Col_p)
OWoInPr : Huge
OLOST : Huge
OSet : Huge
OClass : Huge
OFamily : Huge
OSmall c:Tm[Small] : Huge
-- type constructors (SML Constructors), shared by small and large types: col k
UVoid {k} : k
UUnit {k} : k
UTruth {k} : k
UNat {k} : k
UChar {k} : k
UString {k} : k
UName {k} : k
UCtx {k} : k
UPrf {k} : k
URestr {k} : k
UStmt {k} : k
UTheory {k} : k
UUn {k} i:Nat : k
UList {k} c:Tm[k] : k
UBinaryProduct {k} c:Tm[k] d:Tm[k] : k
UExpression {k} ty:Tm[Huge] : k
UVariable {k} : k
UTyVariable {k} : k
UsVariable {k} ty:Tm[Huge] : k
UType {k} : k
UTerm {k} : k
ULOE {k} : k
-- contexts, theories, statements, restrictions; every sequent slot holds an Fm object
XCtx hs:Tm[*^Fm] : Ctx
ThTau : Theory
ThFau : Theory
ThEau : Theory
ThWau : Theory
AStmt th:Tm[Theory] g:Tm[Ctx] c:Tm[^Fm] : Stmt
RSubst x:Tm[^Var] t:Tm[^LO] : Restr
-- proof certificates (SML Prf_p) at every level n: n = 0 Prf, n = 1 Prf_Expre
PWeakening {n} a:Tm[n:Fm] p:Tm[n:Prf] : n:Prf
PWeak {n} g:Tm[n:Ctx] p:Tm[n:Prf] : n:Prf
PInCtx {n} g:Tm[n:Ctx] p:Tm[n:Prf] : n:Prf
PA0 {n} x:Tm[n:Var] : n:Prf
PA1 {n} g:Tm[n:Ctx] a:Tm[n:Fm] b:Tm[n:Fm] : n:Prf
PA2 {n} g:Tm[n:Ctx] a:Tm[n:Fm] b:Tm[n:Fm] c:Tm[n:Fm] : n:Prf
PA3 {n} g:Tm[n:Ctx] a:Tm[n:Fm] b:Tm[n:Fm] : n:Prf
PA4 {n} g:Tm[n:Ctx] a:Tm[n:Fm] b:Tm[n:Fm] : n:Prf
PA5 {n} g:Tm[n:Ctx] a:Tm[n:Fm] b:Tm[n:Fm] : n:Prf
PA6 {n} g:Tm[n:Ctx] a:Tm[n:Fm] b:Tm[n:Fm] : n:Prf
PA7 {n} g:Tm[n:Ctx] a:Tm[n:Fm] b:Tm[n:Fm] : n:Prf
PA8 {n} g:Tm[n:Ctx] a:Tm[n:Fm] b:Tm[n:Fm] c:Tm[n:Fm] : n:Prf
PA9 {n} g:Tm[n:Ctx] a:Tm[n:Fm] : n:Prf
PA10 {n} g:Tm[n:Ctx] a:Tm[n:Fm] b:Tm[n:Fm] : n:Prf
PA11 {n} g:Tm[n:Ctx] a:Tm[n:Fm] : n:Prf
PA12 {n} g:Tm[n:Ctx] a:Tm[n:Fm] : n:Prf
PA13 {n} g:Tm[n:Ctx] : n:Prf
PCredo {n} p:Tm[n:Prf] : n:Prf
POmnis {n} p:Tm[n:Prf] : n:Prf
PInT {n} p:Tm[n:Prf] : n:Prf
PMP {n} p:Tm[n:Prf] q:Tm[n:Prf] : n:Prf
PIdent {n} th:Tm[n:Theory] a:Tm[n:Fm] : n:Prf
PCut {n} p:Tm[n:Prf] q:Tm[n:Prf] : n:Prf
PAnd1L {n} a:Tm[n+1:Fm] p:Tm[n:Prf] : n:Prf
PAnd2L {n} a:Tm[n+1:Fm] p:Tm[n:Prf] : n:Prf
PAndR {n} p:Tm[n:Prf] q:Tm[n:Prf] : n:Prf
POr1R {n} a:Tm[n+1:Fm] p:Tm[n:Prf] : n:Prf
POr2R {n} a:Tm[n+1:Fm] p:Tm[n:Prf] : n:Prf
POrL {n} p:Tm[n:Prf] q:Tm[n:Prf] : n:Prf
PImplL {n} p:Tm[n:Prf] q:Tm[n:Prf] : n:Prf
PImplR {n} p:Tm[n:Prf] : n:Prf
PNegL {n} a:Tm[n+1:Fm] p:Tm[n:Prf] : n:Prf
PNegR {n} p:Tm[n:Prf] : n:Prf
PForaL {n} a:Tm[n+1:Fm] t:Tm[LO] x:Tm[n:Var] p:Tm[n:Prf] : n:Prf
PExisR {n} a:Tm[n+1:Fm] t:Tm[LO] x:Tm[n:Var] p:Tm[n:Prf] : n:Prf
PForaR {n} a:Tm[n+1:Fm] x:Tm[n:Var] y:Tm[n:Var] ty:Tm[Huge] p:Tm[n:Prf] : n:Prf
PExisL {n} a:Tm[n+1:Fm] x:Tm[n:Var] y:Tm[n:Var] ty:Tm[Huge] p:Tm[n:Prf] : n:Prf
PComprAx {n} bnd:Tm[n:Bnd] : n:Prf
PEpsIndAx {n} c:Tm[n:Cls] : n:Prf
PPowSetAx {n} c:Tm[n:Cls] : n:Prf
PIffFwd {n} a:Tm[n:Fm] b:Tm[n:Fm] : n:Prf
PIffBwd {n} a:Tm[n:Fm] b:Tm[n:Fm] : n:Prf
PIffIntro {n} a:Tm[n:Fm] b:Tm[n:Fm] : n:Prf
PKernelDef {n} f:String xs:Tm[*n:Var] : n:Prf
PLeftInSoundAx {n} x:Tm[n:Var] y:Tm[n:Var] z:Tm[n:Var] : n:Prf
PRightInSoundAx {n} x:Tm[n:Var] y:Tm[n:Var] z:Tm[n:Var] : n:Prf
PHeredityAx {n} x:Tm[n:Var] y:Tm[n:Var] : n:Prf
PSizeLimAx {n} x:Tm[n:Var] : n:Prf
PPairSetAx {n} x:Tm[n:Var] y:Tm[n:Var] : n:Prf
POmegaSetAx {n} : n:Prf
PIfDef {n} a:Tm[n:Fm] c:Tm[n:Cls] d:Tm[n:Cls] x:Tm[n:Var] : n:Prf
PTarskiAx {n} : n:Prf
PSigmaAx {n} a:Tm[n:Fm] t:Tm[n:Cls] x:Tm[n:Var] : n:Prf  -- phi(|t/x|) <-> phi[t/x]
PSigmaClassAx {n} c:Tm[n:Cls] t:Tm[n:Cls] x:Tm[n:Var] : n:Prf
PZetaAx {n} a:Tm[n:Fm] t:Tm[n:Cls] x:Tm[n:Var] : n:Prf  -- let x = t in phi <-> exists x (x = t /\\ phi)
PZetaClassAx {n} c:Tm[n:Cls] t:Tm[n:Cls] x:Tm[n:Var] z:Tm[n:Var] : n:Prf
PBinderDef {n} f:String x:Tm[n:Var] a:Tm[n:Fm] xs:Tm[*n:Var] : n:Prf
PEpsChoiceAx {n} bnd:Tm[n:Bnd] : n:Prf
PEpsClassAx {n} bnd:Tm[n:Bnd] : n:Prf
PThm {n} thm:String : n:Prf
PReflDec {n} a:Tm[n:Fm] : n:Prf  -- IFV, CtxIFV or FFI on literal codes, or its negation
"""

SORT_RE = re.compile(r"^(\*?)(?:(n|n\+1):)?(\^*)(\w+)$")


def parse_sort(text):
    m = SORT_RE.match(text)
    if not m:
        raise ValueError("bad sort " + text)
    lst, level, hats, atom = m.groups()
    return (bool(lst), level, len(hats), atom)


def parse_spec():
    cons = []
    for line in SPEC.strip().splitlines():
        if line.startswith("--"):
            cons.append(("comment", line[2:].strip()))
            continue
        body, _, note = line.partition("  --")
        lhs, res = body.rsplit(" : ", 1)
        words = lhs.split()
        name, rest = words[0], words[1:]
        params = [w.strip("{}") for w in rest if w.startswith("{")]
        args = []
        for w in rest:
            if w.startswith("{"):
                continue
            an, ty = w.split(":", 1)
            m = re.match(r"^(Tm)\[(.*)\]$", ty)
            args.append((an, (m.group(1), parse_sort(m.group(2))) if m else (ty, None)))
        cons.append(("con", (name, params, args, parse_sort(res.strip()), note.strip())))
    return cons


class Lang:
    def sort(self, s):
        lst, level, hats, atom = s
        if atom == "s":
            core = "s"
        elif atom == "k":
            core = "(col k)"
        else:
            core = self.base(atom)
        for _ in range(hats):
            core = self.expr(core)
        if level == "n":
            core = "(up n %s)" % core
        elif level == "n+1":
            core = "(up %s %s)" % (self.succ_n, core)
        if lst:
            core = self.lst(core)
        return core

    def argty(self, ty):
        kind, s = ty
        if kind == "Tm":
            return "Tm " + self.sort(s)
        return self.prim[kind]


class Coq(Lang):
    succ_n = "(S n)"
    list_t = "list"
    prim = {"Name": "Name", "String": "string", "Bool": "bool", "Nat": "nat", "Char": "ascii"}
    params = {"n": "{n : nat}", "s": "{s : Srt}", "k": "{k : ColKind}"}

    def base(self, a):
        return "S" + a

    def expr(self, c):
        return "(SExpr %s)" % c

    def lst(self, c):
        return "(SList %s)" % c


class Lean(Lang):
    succ_n = "(n + 1)"
    list_t = "List"
    prim = {"Name": "Name", "String": "String", "Bool": "Bool", "Nat": "Nat", "Char": "Char"}
    params = {"n": "{n : Nat}", "s": "{s : Srt}", "k": "{k : ColKind}"}

    def base(self, a):
        return ".S" + a

    def expr(self, c):
        return "(.SExpr %s)" % c

    def lst(self, c):
        return "(.SList %s)" % c


def constructors(lang, cons, comment):
    out = []
    for kind, c in cons:
        if kind == "comment":
            out.append("  %s %s" % (comment, c))
            continue
        name, params, args, res, note = c
        parts = ["  | " + name] + [lang.params[p] for p in params]
        parts += ["(%s : %s)" % (an, lang.argty(ty)) for an, ty in args]
        line = " ".join(parts) + " : Tm " + lang.sort(res)
        if note:
            line += "  " + comment + " " + note
        out.append(line)
    return out


def occurs_cases(lang, cons):
    """One case of occurs per constructor: names of EVar and KName, through every argument."""
    out = []
    for kind, c in cons:
        if kind == "comment":
            continue
        name, _, args, _, _ = c
        pat = " ".join([name] + [an if k in ("Tm", "Name") else "_" for an, (k, _) in args])
        terms = []
        for an, (k, s) in args:
            if k == "Tm":
                terms.append("occurs needle %s" % an)
            elif k == "Name":
                terms.append(lang.name_eq(an))
        out.append(lang.case(pat, lang.disj(terms)))
    return out


class CoqOcc(Coq):
    def name_eq(self, an):
        return "String.eqb needle %s" % an

    def disj(self, ts):
        if not ts:
            return "false"
        e = ts[-1]
        for t in reversed(ts[:-1]):
            e = "orb (%s) (%s)" % (t, e)
        return e

    def case(self, pat, body):
        return "  | %s => %s" % (pat, body)


class LeanOcc(Lean):
    def name_eq(self, an):
        return "needle == %s" % an

    def disj(self, ts):
        return " || ".join("(%s)" % t for t in ts) if ts else "false"

    def case(self, pat, body):
        return "  | _, .%s => %s" % (pat, body)


HEADER = """\
Generated by formal/gen_typetheory.py; edit the spec there, not this file.
A model of the structure of program/types/typetheory.ML as one sort-indexed inductive family.

[WHY] In SML each sort and each metalevel is a separate datatype: a pattern functor X_p with up
to 12 type parameters, tied by hand at every level (Truth_Expre, Prf / Prf_Expre,
Large_Obj_Expre / Large_Term_Expre, Small_Obj_Expre / Small_Term_Expre), wrapped in sion/expre.
Here:
- the sort is an index (Tm : Srt -> Type), so one parameter replaces the 12;
- "expre" is the sort former SExpr, so Fm = Truth_Expre sion expre sion is Tm (SExpr SFm), and
  the metalevel of a sort is the number of SExpr in it (lvl);
- the "sion" constructors (EVar, EAnti, EEval, ESubst, ELet, EIf, ELOS) exist once, for every sort;
- families that SML instantiates once per metalevel (Prf_p, Large_Obj_p, Small_Obj_p, the typed
  binder) have constructors quantified over the level n, with sorts up n S;
- small and large types share the type constructors through ColKind;
- there are no pattern functors (_p): every constructor is a constructor of Tm.
Difference from SML: the sion constructors exist at every sort, also where SML has an unwrapped
type (the level-0 Prf, Fm_TyBound_t); the checker, not the syntax, would exclude them there."""


def coq_file(cons):
    c = CoqOcc()
    L = ["(* " + HEADER.replace("\n", "\n   ") + " *)", "",
         "From Coq Require Import String Ascii.",
         "Open Scope string_scope.", "", "Definition Name := string.", "",
         "Inductive Srt : Type :="]
    L += ["| S%s  (* %s *)" % (b, d) for b, d in BASE]
    L += ["| SList (s : Srt)  (* lists *)",
          "| SExpr (s : Srt).  (* expressions denoting codes of sort s: one metalevel up *)", "",
          "Fixpoint up (n : nat) (s : Srt) : Srt :=",
          "  match n with O => s | S m => SExpr (up m s) end.", "",
          "Fixpoint lvl (s : Srt) : nat :=",
          "  match s with SExpr t => S (lvl t) | _ => O end.", "",
          "Inductive ColKind : Type := KSmall | KHuge.",
          "Definition col (k : ColKind) : Srt := match k with KSmall => SSmall | KHuge => SHuge end.",
          "", "Inductive Tm : Srt -> Type :="]
    L += [l.replace("  -- ", "  (* ", 1) + " *)" if l.lstrip().startswith("-- ") else
          (l.replace("  -- ", "  (* ") + " *)" if "  -- " in l else l)
          for l in constructors(c, cons, "--")]
    L[-1] += "."
    L += ["", "(* Does the name needle occur in t (as a variable or a variable name)? *)",
          "Fixpoint occurs (needle : Name) {s : Srt} (t : Tm s) {struct t} : bool :=",
          "  match t with"]
    L += occurs_cases(c, cons)
    L += ["  end.", "", COQ_TAIL]
    return "\n".join(L) + "\n"


COQ_TAIL = """\
(* The SML names, as abbreviations. *)
Definition Fm         := Tm (SExpr SFm).    (* Truth_Expre sion expre sion *)
Definition Large_Obj  := Tm SLO.            (* Large_Obj_Expre sion *)
Definition Large_Term := Tm (up 1 SLO).     (* Large_Term_Expre sion *)
Definition Prf        := Tm SPrf.
Definition Prf_Expre  := Tm (up 1 SPrf).

Lemma lvl_up : forall n s, lvl (up n s) = n + lvl s.
Proof. induction n; intro s; simpl; [reflexivity | now rewrite IHn]. Qed.

Lemma lvl_quote : forall s (e : Tm s), lvl (SExpr s) = S (lvl s).
Proof. reflexivity. Qed.

Lemma occurs_quote : forall x s (e : Tm s), occurs x (HQuote e) = occurs x e.
Proof. reflexivity. Qed.

(* One constructor serves both levels. *)
Example vclass0 : Large_Obj  := @VClass 0 (CEnc (EVar "v")).
Example vclass1 : Large_Term := @VClass 1 (HQuote (CEnc (EVar "v"))).
Example mp1 : Prf_Expre := @PMP 1 (EVar "p") (@PThm 1 "thm_x").
Example listnat : Tm SHuge := @UList KHuge (@UNat KHuge).

(* A sequent  |- forall (x : Set), x in x -> x in x  with a quoted conclusion. *)
Example seq : Tm SStmt :=
  AStmt ThWau (XCtx LNil)
    (HQuote (TFora (@Bnd 0 (KName "x") OSet
       (TImpl (TIn (EVar "x") (EVar "x")) (TIn (EVar "x") (EVar "x")))))).

Example seq_occurs : occurs "x" seq = true := eq_refl.
Example seq_fresh : occurs "y" seq = false := eq_refl.
Example lvl_fm : lvl (SExpr (SExpr SFm)) = 2 := eq_refl."""


def lean_file(cons):
    c = LeanOcc()
    L = ["/-", HEADER, "-/", "namespace ObeliskModels.TypeTheory", "", "abbrev Name := String", "",
         "inductive Srt : Type where"]
    L += ["  | S%s  -- %s" % (b, d) for b, d in BASE]
    L += ["  | SList (s : Srt)  -- lists",
          "  | SExpr (s : Srt)  -- expressions denoting codes of sort s: one metalevel up",
          "  deriving DecidableEq, Repr", "",
          "def up : Nat → Srt → Srt", "  | 0, s => s", "  | n + 1, s => .SExpr (up n s)", "",
          "def lvl : Srt → Nat", "  | .SExpr t => lvl t + 1", "  | _ => 0", "",
          "inductive ColKind : Type where", "  | KSmall | KHuge", "",
          "def col : ColKind → Srt", "  | .KSmall => .SSmall", "  | .KHuge => .SHuge", "",
          "inductive Tm : Srt → Type where"]
    L += constructors(c, cons, "--")
    L += ["", "/-- Does the name needle occur in t (as a variable or a variable name)? -/",
          "def occurs (needle : Name) : {s : Srt} → Tm s → Bool"]
    L += occurs_cases(c, cons)
    L += ["", LEAN_TAIL, "", "end ObeliskModels.TypeTheory"]
    return "\n".join(L) + "\n"


LEAN_TAIL = """\
-- The SML names, as abbreviations.
abbrev Fm := Tm (.SExpr .SFm)        -- Truth_Expre sion expre sion
abbrev LargeObj := Tm .SLO           -- Large_Obj_Expre sion
abbrev LargeTerm := Tm (up 1 .SLO)   -- Large_Term_Expre sion
abbrev Prf := Tm .SPrf
abbrev PrfExpre := Tm (up 1 .SPrf)

theorem lvl_up : ∀ n s, lvl (up n s) = n + lvl s := by
  intro n s
  induction n with
  | zero => simp [up]
  | succ n ih => simp [up, lvl, ih]; omega

theorem occurs_quote (x : Name) {s : Srt} (e : Tm s) : occurs x (.HQuote e) = occurs x e :=
  rfl

-- One constructor serves both levels.
example : LargeObj := Tm.VClass (n := 0) (.CEnc (.EVar "v"))
example : LargeTerm := Tm.VClass (n := 1) (.HQuote (.CEnc (.EVar "v")))
example : PrfExpre := Tm.PMP (n := 1) (.EVar "p") (.PThm "thm_x")
example : Tm .SHuge := Tm.UList (k := .KHuge) .UNat

-- A sequent  |- forall (x : Set), x in x -> x in x  with a quoted conclusion.
def seq : Tm .SStmt :=
  .AStmt .ThWau (.XCtx .LNil)
    (.HQuote (.TFora (Tm.Bnd (n := 0) (.KName "x") .OSet
      (.TImpl (.TIn (.EVar "x") (.EVar "x")) (.TIn (.EVar "x") (.EVar "x"))))))

example : occurs "x" seq = true := by decide
example : occurs "y" seq = false := by decide
example : lvl (.SExpr (.SExpr .SFm)) = 2 := rfl"""


SML = os.path.join(HERE, "..", "program", "types", "typetheory.ML")
SML_TYPES = ["sion", "expre", "Constructors", "Huge_Col_p", "Small_Col_p", "Truth_p", "Class_p",
             "Large_Obj_p", "Small_Obj_p", "Stmt_p", "Theory_p", "Prf_p"]
# SML constructors with no model constructor, and why.
SML_ONLY = {
    "U_WIP": "a debugging placeholder",
    "EInject": "a constructor of sort S is already a Tm S; injection is implicit",
    "OpConstructor": "the U constructors are constructors of Tm (col k)",
    "SYpConstructor": "the U constructors are constructors of Tm (col k)",
}
# Model constructors for SML types outside the _p datatypes (Enumeration_Expre, Nat_p,
# String_Expre, Name, 'a TyBound_t, Family_Expre, Ctx, Restr_Expre, 'A List).
MODEL_ONLY = {"KUnit", "KBool", "KChar", "KZ", "KS", "KStr", "KName", "Bnd", "FId", "XCtx",
              "RSubst", "LNil", "LCons"}


def strip_comments(text):
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("(*", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("*)", i):
            depth, i = depth - 1, i + 2
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


def sml_constructors():
    text = strip_comments(open(SML, encoding="utf-8").read())
    names = []
    for ty in SML_TYPES:
        m = re.search(r"(?:\)|\b|')\s*%s\s*=" % re.escape(ty), text)
        rest = text[m.end():]
        body = rest[:re.search(r";|\n\s*and\b|\ndatatype\b", rest).start()]
        names += re.findall(r"(?:^|\|)\s*([A-Za-z_]\w*)", body)
    return names


def model_name(sml):
    """The model's name for an SML constructor: P..._prf -> P..., Tp/Cp/Op/SDp/Ip/Ap prefixes
    -> T/C/O/SD/Th/A, underscores dropped."""
    n = re.sub(r"_prf$", "", sml)
    for old, new in [("SDp", "SD"), ("Tp", "T"), ("Cp", "C"), ("Op", "O"), ("Ip", "Th"),
                     ("Ap", "A")]:
        if n.startswith(old):
            n = new + n[len(old):]
            break
    return n.replace("_", "")


def check(cons):
    model = {c[0] for kind, c in cons if kind == "con"}
    sml = [n for n in sml_constructors() if n not in SML_ONLY]
    missing = sorted(model_name(n) + " (SML " + n + ")" for n in sml if model_name(n) not in model)
    extra = sorted(model - {model_name(n) for n in sml} - MODEL_ONLY)
    for label, xs in [("missing in the model", missing), ("not in typetheory.ML", extra)]:
        if xs:
            print(label + ": " + ", ".join(xs))
    print("checked %d SML constructors against %d model constructors" % (len(sml), len(model)))
    return not (missing or extra)


def main():
    cons = parse_spec()
    if "--check" in sys.argv:
        sys.exit(0 if check(cons) else 1)
    for path, text in [("rocq/TypeTheory.v", coq_file(cons)),
                       ("lean/ObeliskModels/TypeTheory.lean", lean_file(cons))]:
        with open(os.path.join(HERE, path), "w", encoding="utf-8") as f:
            f.write(text)
        print("wrote formal/" + path)


if __name__ == "__main__":
    main()
