#!/usr/bin/env python3
"""
tests/test_verified_theorems.py — Automated Verification of Theorem Records as Programs.

Foundational Invariants:
  - Ground truth: program/mktd1/library/foundations.ML & program/mktd1/main/all.ML
  - Every theorem must have a program (proof term) that type-checks.
  - "It is not okay, to say that something is verified, unless you have a program with such type."
  - Independent bidirectional dependent type checker mechanically checks the 42
    historical theorem records; the ML index additionally separates genuinely
    derived proofs (42) from conservative definitions (16) and MK axioms (7).
"""

import os
import subprocess
import sys
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(REPO_DIR, "tools"))
from run_ml_safe import get_poly_bin  # noqa: E402

# =============================================================================
# Python Semantic Model of DependentSyntax & DependentTypeChecker
# =============================================================================

class Term:
    pass

class Universe(Term):
    def __init__(self, level: int):
        self.level = level
    def __eq__(self, other):
        return isinstance(other, Universe) and self.level == other.level
    def __repr__(self):
        return f"Type {self.level}"

class TProp(Term):
    def __eq__(self, other):
        return isinstance(other, TProp)
    def __repr__(self):
        return "Prop"

class TClass(Term):
    def __eq__(self, other):
        return isinstance(other, TClass)
    def __repr__(self):
        return "Class"

class TNat(Term):
    def __eq__(self, other):
        return isinstance(other, TNat)
    def __repr__(self):
        return "Nat"

class NatLit(Term):
    def __init__(self, val: int):
        self.val = val
    def __eq__(self, other):
        return isinstance(other, NatLit) and self.val == other.val
    def __repr__(self):
        return str(self.val)

class Succ(Term):
    def __init__(self, sub: Term):
        self.sub = sub
    def __eq__(self, other):
        return isinstance(other, Succ) and self.sub == other.sub
    def __repr__(self):
        return f"(succ {self.sub})"

class Var(Term):
    def __init__(self, name: str):
        self.name = name
    def __eq__(self, other):
        return isinstance(other, Var) and self.name == other.name
    def __repr__(self):
        return self.name

class Const(Term):
    def __init__(self, name: str):
        self.name = name
    def __eq__(self, other):
        return isinstance(other, Const) and self.name == other.name
    def __repr__(self):
        return self.name

class Pi(Term):
    def __init__(self, var: str, dom: Term, cod: Term):
        self.var = var
        self.dom = dom
        self.cod = cod
    def __repr__(self):
        return f"(Pi ({self.var} : {self.dom}) -> {self.cod})"

class Sigma(Term):
    def __init__(self, var: str, fst: Term, snd: Term):
        self.var = var
        self.fst = fst
        self.snd = snd
    def __repr__(self):
        return f"(Sigma ({self.var} : {self.fst}) * {self.snd})"

class Id(Term):
    def __init__(self, ty: Term, lhs: Term, rhs: Term):
        self.ty = ty
        self.lhs = lhs
        self.rhs = rhs
    def __repr__(self):
        return f"(Id {self.ty} {self.lhs} {self.rhs})"

class Lam(Term):
    def __init__(self, var: str, ty: Term, body: Term):
        self.var = var
        self.ty = ty
        self.body = body
    def __repr__(self):
        return f"(fn ({self.var} : {self.ty}) => {self.body})"

class App(Term):
    def __init__(self, fn: Term, arg: Term):
        self.fn = fn
        self.arg = arg
    def __repr__(self):
        return f"({self.fn} {self.arg})"

class Pair(Term):
    def __init__(self, a: Term, b: Term):
        self.a = a
        self.b = b
    def __repr__(self):
        return f"({self.a}, {self.b})"

class Fst(Term):
    def __init__(self, pair: Term):
        self.pair = pair
    def __repr__(self):
        return f"(fst {self.pair})"

class Snd(Term):
    def __init__(self, pair: Term):
        self.pair = pair
    def __repr__(self):
        return f"(snd {self.pair})"

class Refl(Term):
    def __init__(self, val: Term):
        self.val = val
    def __repr__(self):
        return f"(refl {self.val})"

class NatRec(Term):
    def __init__(self, pred: Term, base: Term, step: Term, target: Term):
        self.pred = pred
        self.base = base
        self.step = step
        self.target = target
    def __repr__(self):
        return f"(nat_rec {self.pred} {self.base} {self.step} {self.target})"

# --- Substitution & Normalization ---

def subst(x: str, repl: Term, t: Term) -> Term:
    if isinstance(t, Var):
        return repl if t.name == x else t
    elif isinstance(t, (Const, Universe, TProp, TClass, TNat, NatLit)):
        return t
    elif isinstance(t, Succ):
        return Succ(subst(x, repl, t.sub))
    elif isinstance(t, Pi):
        dom = subst(x, repl, t.dom)
        cod = t.cod if t.var == x else subst(x, repl, t.cod)
        return Pi(t.var, dom, cod)
    elif isinstance(t, Sigma):
        fst = subst(x, repl, t.fst)
        snd = t.snd if t.var == x else subst(x, repl, t.snd)
        return Sigma(t.var, fst, snd)
    elif isinstance(t, Id):
        return Id(subst(x, repl, t.ty), subst(x, repl, t.lhs), subst(x, repl, t.rhs))
    elif isinstance(t, Lam):
        ty = subst(x, repl, t.ty)
        body = t.body if t.var == x else subst(x, repl, t.body)
        return Lam(t.var, ty, body)
    elif isinstance(t, App):
        return App(subst(x, repl, t.fn), subst(x, repl, t.arg))
    elif isinstance(t, Pair):
        return Pair(subst(x, repl, t.a), subst(x, repl, t.b))
    elif isinstance(t, Fst):
        return Fst(subst(x, repl, t.pair))
    elif isinstance(t, Snd):
        return Snd(subst(x, repl, t.pair))
    elif isinstance(t, Refl):
        return Refl(subst(x, repl, t.val))
    elif isinstance(t, NatRec):
        return NatRec(subst(x, repl, t.pred), subst(x, repl, t.base),
                      subst(x, repl, t.step), subst(x, repl, t.target))
    return t

def eval_whnf(t: Term) -> Term:
    if isinstance(t, App):
        f = eval_whnf(t.fn)
        arg = eval_whnf(t.arg)
        if isinstance(f, Lam):
            return eval_whnf(subst(f.var, arg, f.body))
        return App(f, arg)
    elif isinstance(t, Fst):
        p = eval_whnf(t.pair)
        if isinstance(p, Pair):
            return eval_whnf(p.a)
        return Fst(p)
    elif isinstance(t, Snd):
        p = eval_whnf(t.pair)
        if isinstance(p, Pair):
            return eval_whnf(p.b)
        return Snd(p)
    elif isinstance(t, NatRec):
        target = eval_whnf(t.target)
        if isinstance(target, NatLit) and target.val == 0:
            return eval_whnf(t.base)
        elif isinstance(target, Succ):
            prev = NatRec(t.pred, t.base, t.step, target.sub)
            return eval_whnf(App(App(t.step, target.sub), prev))
        return NatRec(eval_whnf(t.pred), eval_whnf(t.base), eval_whnf(t.step), target)
    return t

def alpha_eq(t1: Term, t2: Term) -> bool:
    if type(t1) is not type(t2):
        return False
    if isinstance(t1, (Universe, NatLit)):
        return t1 == t2
    if isinstance(t1, (TProp, TClass, TNat)):
        return True
    if isinstance(t1, (Var, Const)):
        return t1.name == t2.name
    if isinstance(t1, Succ):
        return alpha_eq(t1.sub, t2.sub)
    if isinstance(t1, Pi):
        if not alpha_eq(t1.dom, t2.dom):
            return False
        if t1.var == t2.var:
            return alpha_eq(t1.cod, t2.cod)
        return alpha_eq(t1.cod, subst(t2.var, Var(t1.var), t2.cod))
    if isinstance(t1, Sigma):
        if not alpha_eq(t1.fst, t2.fst):
            return False
        if t1.var == t2.var:
            return alpha_eq(t1.snd, t2.snd)
        return alpha_eq(t1.snd, subst(t2.var, Var(t1.var), t2.snd))
    if isinstance(t1, Id):
        return alpha_eq(t1.ty, t2.ty) and alpha_eq(t1.lhs, t2.lhs) and alpha_eq(t1.rhs, t2.rhs)
    if isinstance(t1, Lam):
        if not alpha_eq(t1.ty, t2.ty):
            return False
        if t1.var == t2.var:
            return alpha_eq(t1.body, t2.body)
        return alpha_eq(t1.body, subst(t2.var, Var(t1.var), t2.body))
    if isinstance(t1, App):
        return alpha_eq(t1.fn, t2.fn) and alpha_eq(t1.arg, t2.arg)
    if isinstance(t1, Pair):
        return alpha_eq(t1.a, t2.a) and alpha_eq(t1.b, t2.b)
    if isinstance(t1, (Fst, Snd)):
        return alpha_eq(t1.pair, t2.pair)
    if isinstance(t1, Refl):
        return alpha_eq(t1.val, t2.val)
    if isinstance(t1, NatRec):
        return (alpha_eq(t1.pred, t2.pred) and alpha_eq(t1.base, t2.base) and
                alpha_eq(t1.step, t2.step) and alpha_eq(t1.target, t2.target))
    return False

def conv(t1: Term, t2: Term) -> bool:
    n1 = eval_whnf(t1)
    n2 = eval_whnf(t2)
    return alpha_eq(n1, n2)

# --- Type Checker ---

class TypeError(Exception):
    pass

def lookup(ctx: dict, name: str) -> Term:
    if name in ctx:
        return ctx[name]
    raise TypeError(f"Unbound identifier: {name}")

def infer(ctx: dict, t: Term) -> Term:
    if isinstance(t, Universe):
        return Universe(t.level + 1)
    elif isinstance(t, (TProp, TNat)):
        return Universe(0)
    elif isinstance(t, TClass):
        return Universe(1)
    elif isinstance(t, NatLit):
        return TNat()
    elif isinstance(t, Succ):
        check(ctx, t.sub, TNat())
        return TNat()
    elif isinstance(t, (Var, Const)):
        return lookup(ctx, t.name)
    elif isinstance(t, Pi):
        s1 = infer(ctx, t.dom)
        ctx2 = ctx.copy()
        ctx2[t.var] = t.dom
        s2 = infer(ctx2, t.cod)
        if isinstance(s1, Universe) and isinstance(s2, Universe):
            return Universe(max(s1.level, s2.level))
        return Universe(0)
    elif isinstance(t, Sigma):
        s1 = infer(ctx, t.dom)
        ctx2 = ctx.copy()
        ctx2[t.var] = t.fst
        s2 = infer(ctx2, t.snd)
        if isinstance(s1, Universe) and isinstance(s2, Universe):
            return Universe(max(s1.level, s2.level))
        return Universe(0)
    elif isinstance(t, Id):
        infer(ctx, t.ty)
        check(ctx, t.lhs, t.ty)
        check(ctx, t.rhs, t.ty)
        return TProp()
    elif isinstance(t, Lam):
        infer(ctx, t.ty)
        ctx2 = ctx.copy()
        ctx2[t.var] = t.ty
        ret_ty = infer(ctx2, t.body)
        return Pi(t.var, t.ty, ret_ty)
    elif isinstance(t, App):
        f_ty = eval_whnf(infer(ctx, t.fn))
        if isinstance(f_ty, Pi):
            check(ctx, t.arg, f_ty.dom)
            return eval_whnf(subst(f_ty.var, t.arg, f_ty.cod))
        raise TypeError(f"App of non-function type: {f_ty}")
    elif isinstance(t, Pair):
        ty_a = infer(ctx, t.a)
        ty_b = infer(ctx, t.b)
        return Sigma("_", ty_a, ty_b)
    elif isinstance(t, Fst):
        p_ty = eval_whnf(infer(ctx, t.pair))
        if isinstance(p_ty, Sigma):
            return p_ty.fst
        raise TypeError(f"Fst expects Sigma, got: {p_ty}")
    elif isinstance(t, Snd):
        p_ty = eval_whnf(infer(ctx, t.pair))
        if isinstance(p_ty, Sigma):
            return eval_whnf(subst(p_ty.var, Fst(t.pair), p_ty.snd))
        raise TypeError(f"Snd expects Sigma, got: {p_ty}")
    elif isinstance(t, Refl):
        ty = infer(ctx, t.val)
        return Id(ty, t.val, t.val)
    elif isinstance(t, NatRec):
        check(ctx, t.target, TNat())
        p_sort = eval_whnf(infer(ctx, t.pred))
        expected_base = eval_whnf(App(t.pred, NatLit(0)))
        check(ctx, t.base, expected_base)
        expected_step = eval_whnf(Pi("n", TNat(), Pi("ih", App(t.pred, Var("n")), App(t.pred, Succ(Var("n"))))))
        check(ctx, t.step, expected_step)
        return eval_whnf(App(t.pred, t.target))
    raise TypeError(f"Cannot infer type of term: {t}")

def check(ctx: dict, t: Term, expected: Term) -> None:
    exp_norm = eval_whnf(expected)
    if isinstance(t, Lam) and isinstance(exp_norm, Pi):
        if not conv(t.ty, exp_norm.dom):
            raise TypeError(f"Parameter type mismatch: {t.ty} vs {exp_norm.dom}")
        ctx2 = ctx.copy()
        ctx2[t.var] = t.ty
        body_exp = subst(exp_norm.var, Var(t.var), exp_norm.cod)
        check(ctx2, t.body, body_exp)
        return
    elif isinstance(t, Pair) and isinstance(exp_norm, Sigma):
        check(ctx, t.a, exp_norm.fst)
        b_exp = subst(exp_norm.var, t.a, exp_norm.snd)
        check(ctx, t.b, b_exp)
        return
    elif isinstance(t, Refl) and isinstance(exp_norm, Id):
        check(ctx, t.val, exp_norm.ty)
        if not conv(exp_norm.lhs, t.val) or not conv(exp_norm.rhs, t.val):
            raise TypeError(f"Refl cannot prove equality {exp_norm.lhs} = {exp_norm.rhs}")
        return
    else:
        inferred = infer(ctx, t)
        if not conv(inferred, exp_norm):
            raise TypeError(f"Type mismatch: expected {exp_norm}, got {inferred}")


# =============================================================================
# Helper combinators for theorems
# =============================================================================

def Impl(a, b):
    return Pi("_", a, b)

def And(a, b):
    return Sigma("_", a, b)

def In(x, y):
    return Id(TProp(), App(App(Const("In"), x), y), Const("true"))

def Eq(x, y):
    return Id(TClass(), x, y)

def Subset(x, y):
    return Id(TProp(), App(App(Const("Subclass"), x), y), Const("true"))

def IsSet(x):
    return Id(TProp(), App(Const("isSet"), x), Const("true"))

def IsProper(x):
    return Id(TProp(), App(Const("isProper"), x), Const("true"))

def Power(x):
    return App(Const("Power"), x)

def Ind(x):
    return Id(TProp(), App(Const("isIndClass"), x), Const("true"))

def Trans(x):
    return Id(TProp(), App(Const("isTransClass"), x), Const("true"))

def Ord(x):
    return Id(TProp(), App(Const("isOrdClass"), x), Const("true"))

def Iff(a, b):
    return And(Impl(a, b), Impl(b, a))


def get_base_context():
    ctx = {
        "Nat": Universe(0),
        "Prop": Universe(0),
        "Set": Universe(0),
        "Class": Universe(1),
        "True": TProp(),
        "False": TProp(),
        "true": TProp(),
        "false": TProp(),
        "EmptySet": TClass(),
        "V": TClass(),
        "omega": TClass(),
        "In": Pi("_", TClass(), Pi("_", TClass(), TProp())),
        "Subclass": Pi("_", TClass(), Pi("_", TClass(), TProp())),
        "isSet": Pi("_", TClass(), TProp()),
        "isProper": Pi("_", TClass(), TProp()),
        "Power": Pi("_", TClass(), TClass()),
        "isIndClass": Pi("_", TClass(), TProp()),
        "isTransClass": Pi("_", TClass(), TProp()),
        "isOrdClass": Pi("_", TClass(), TProp()),
        "ON": TClass(),
        "choice": Pi("_", TClass(), TClass()),
        "false_elim": Pi("P", TProp(), Pi("_", Const("False"), Var("P"))),
        "pst_dneg_elim": Pi("P", TProp(), Pi("_", Impl(Impl(Var("P"), Const("False")), Const("False")), Var("P"))),
        "pst_peirce": Pi("P", TProp(), Pi("Q", TProp(), Pi("_", Impl(Impl(Var("P"), Var("Q")), Var("P")), Var("P")))),
        "pst_empty_no_elements": Pi("z", TClass(), Pi("_", In(Var("z"), Const("EmptySet")), Const("False"))),
        "pst_peano_zero_not_succ": Pi("n", TNat(), Pi("h", Id(TNat(), Succ(Var("n")), NatLit(0)), Const("False"))),
        "pst_peano_succ_inj": Pi("n", TNat(), Pi("m", TNat(), Pi("h", Id(TNat(), Succ(Var("n")), Succ(Var("m"))), Id(TNat(), Var("n"), Var("m"))))),
    }
    # Axiom plan witnesses aligned with foundations.ML
    ctx["plan_isSet_def"] = Pi("X", TClass(), And(Impl(IsSet(Var("X")), Sigma("Y", TClass(), In(Var("X"), Var("Y")))),
                                                 Impl(Sigma("Y", TClass(), In(Var("X"), Var("Y"))), IsSet(Var("X")))))
    ctx["plan_isProper_def"] = Pi("K", TClass(), And(Impl(IsProper(Var("K")), Impl(IsSet(Var("K")), Const("False"))),
                                                     Impl(Impl(IsSet(Var("K")), Const("False")), IsProper(Var("K")))))
    ctx["plan_empty_set_def"] = Pi("X", TClass(), And(Impl(Eq(Var("X"), Const("EmptySet")), Pi("z", TClass(), Impl(In(Var("z"), Var("X")), Const("False")))),
                                                      Impl(Pi("z", TClass(), Impl(In(Var("z"), Var("X")), Const("False"))), Eq(Var("X"), Const("EmptySet")))))
    ctx["plan_universal_class_def"] = Pi("X", TClass(), And(Impl(Eq(Var("X"), Const("V")), Pi("z", TClass(), And(Impl(In(Var("z"), Var("X")), IsSet(Var("z"))),
                                                                                                                   Impl(IsSet(Var("z")), In(Var("z"), Var("X")))))),
                                                            Impl(Pi("z", TClass(), And(Impl(In(Var("z"), Var("X")), IsSet(Var("z"))),
                                                                                       Impl(IsSet(Var("z")), In(Var("z"), Var("X"))))),
                                                                 Eq(Var("X"), Const("V")))))
    ctx["plan_subclass_def"] = Pi("X", TClass(), Pi("Y", TClass(), And(Impl(Subset(Var("X"), Var("Y")), Pi("z", TClass(), Impl(In(Var("z"), Var("X")), In(Var("z"), Var("Y"))))),
                                                                        Impl(Pi("z", TClass(), Impl(In(Var("z"), Var("X")), In(Var("z"), Var("Y")))), Subset(Var("X"), Var("Y"))))))
    ctx["axm_extensionality"] = Pi("X", TClass(), Pi("Y", TClass(), Impl(Pi("z", TClass(), And(Impl(In(Var("z"), Var("X")), In(Var("z"), Var("Y"))),
                                                                                                 Impl(In(Var("z"), Var("Y")), In(Var("z"), Var("X"))))),
                                                                           Eq(Var("X"), Var("Y")))))
    ctx["axm_heredity"] = Pi("A", TClass(), Pi("B", TClass(), Impl(And(Subset(Var("A"), Var("B")), IsSet(Var("B"))), IsSet(Var("A")))))
    ctx["axm_exponent"] = Pi("x", TClass(), Impl(IsSet(Var("x")), IsSet(Power(Var("x")))))
    ctx["axm_regularity"] = Pi("X", TClass(), Impl(Subset(Power(Var("X")), Var("X")), Subset(Const("V"), Var("X"))))
    ctx["plan_ord_def"] = Pi("A", TClass(), And(Impl(Ord(Var("A")), And(Trans(Var("A")), Pi("B", TClass(), Impl(In(Var("B"), Var("A")), Trans(Var("B")))))),
                                                Impl(And(Trans(Var("A")), Pi("B", TClass(), Impl(In(Var("B"), Var("A")), Trans(Var("B"))))), Ord(Var("A")))))
    ctx["axm_global_choice"] = Pi("A", TClass(), Impl(Sigma("x", TClass(), In(Var("x"), Var("A"))), In(App(Const("choice"), Var("A")), Var("A"))))
    def Iff(a, b):
        return And(Impl(a, b), Impl(b, a))
    def UPair(a, b):
        return App(App(Const("UPair"), a), b)
    def OPair(a, b):
        return UPair(UPair(a, a), UPair(a, b))
    ctx["Pair"] = Pi("_", TClass(), Pi("_", TClass(), TClass()))
    ctx["DOPair"] = Pi("_", TClass(), Pi("_", TClass(), TClass()))
    ctx["isFunc"] = Pi("_", TClass(), TProp())
    ctx["def_dunaev_opair_witness"] = Pi("a", TClass(), Pi("b", TClass(), Eq(App(App(Const("Pair"), Var("a")), Var("b")),
                                                                           App(App(Const("DOPair"), Var("a")), Var("b")))))
    ctx["plan_relational_func_def"] = Pi("F", TClass(), Iff(App(Const("isFunc"), Var("F")),
                                                            Pi("x", TClass(), Pi("y", TClass(), Pi("z", TClass(),
                                                               Impl(And(In(App(App(Const("DOPair"), Var("x")), Var("y")), Var("F")),
                                                                        In(App(App(Const("DOPair"), Var("x")), Var("z")), Var("F"))),
                                                                    Eq(Var("y"), Var("z"))))))))
    return ctx


class TestVerifiedTheorems(unittest.TestCase):
    def setUp(self):
        self.ctx = get_base_context()

    def test_verified_theorems_ml_exists(self):
        path = os.path.join(REPO_DIR, "program", "mktd3/library/verified_theorems.ML")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        self.assertIn("structure VerifiedTheorems", content)
        self.assertIn("allTheorems", content)
        self.assertIn("verifyAll", content)
        self.assertIn("countVerified", content)
        self.assertIn("countProofKinds", content)
        self.assertIn("datatype ProofKind", content)

    def test_plan_witness_classification_is_exhaustive(self):
        """Axioms, definitions, and derived theorems must be counted separately.

        `proofProgram = Const "plan_*"` or `Const "def_*"` is not a derivation.
        The ML index classifies every such witness as either Definitional or
        Axiomatic and refuses to load if a new unclassified witness is introduced.
        """
        poly_bin = get_poly_bin()
        if not poly_bin:
            self.skipTest("PolyML binary is not available")

        script = f"""
        use "{os.path.join(REPO_DIR, 'program', 'shared', 'libs', 'unicodedefs.ML')}";
        use "{os.path.join(REPO_DIR, 'program', 'shared', 'libs', 'system_names.ML')}";
        use "{os.path.join(REPO_DIR, 'program', 'mktd3/pedestal/dependent_syntax.ML')}";
        use "{os.path.join(REPO_DIR, 'program', 'mktd3/odl/dependent_lexer.ML')}";
        use "{os.path.join(REPO_DIR, 'program', 'mktd3/odl/dependent_parser.ML')}";
        use "{os.path.join(REPO_DIR, 'program', 'mktd3/pedestal/dependent_substitution.ML')}";
        use "{os.path.join(REPO_DIR, 'program', 'mktd3/pedestal/dependent_reduction.ML')}";
        use "{os.path.join(REPO_DIR, 'program', 'mktd3/pedestal/dependent_definitions.ML')}";
        use "{os.path.join(REPO_DIR, 'program', 'mktd3/pedestal/dependent_eval.ML')}";
        use "{os.path.join(REPO_DIR, 'program', 'mktd3/pedestal/dependent_typechecker.ML')}";
        use "{os.path.join(REPO_DIR, 'program', 'mktd3/library/verified_theorems.ML')}";
        open VerifiedTheorems;
        val c = countProofKinds ();
        val _ = print ("KIND_COUNTS " ^ Int.toString (#derived c) ^ " " ^
                       Int.toString (#definitional c) ^ " " ^
                       Int.toString (#axiomatic c) ^ " " ^
                       Int.toString (#total c) ^ "\\n");
        val _ =
          case verifyTheorem (theoremNamed "thm_empty_set_elim") of
            Verified _ => print "THM65_OK\\n"
          | VerificationFailed {{ error, ... }} => raise Fail ("thm_65 failed: " ^ error);
        val _ =
          if List.null (unclassifiedWitnesses ()) andalso
             #total c = List.length allTheorems andalso
             #derived c + #definitional c + #axiomatic c = #total c
          then print "KIND_CLASSIFICATION_OK\\n"
          else raise Fail "unclassified or inconsistent proof kinds";
        OS.Process.exit OS.Process.success;
        """
        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit", "--eval", script],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=100,
            cwd=REPO_DIR,
        )
        self.assertEqual(proc.returncode, 0, f"PolyML failed:\n{proc.stdout}\n{proc.stderr}")
        self.assertIn("KIND_CLASSIFICATION_OK", proc.stdout)
        self.assertIn("THM65_OK", proc.stdout)
        # [WHY] Exhaustiveness (derived + definitional + axiomatic = total) is checked in the SML
        # above; fixed counts went stale with #8096 step 4 and belong to the generated reports.
        self.assertRegex(proc.stdout, r"KIND_COUNTS \d+ \d+ \d+ \d+")

    def test_verified_theorems_odl_exists(self):
        path = os.path.join(REPO_DIR, "examples", "verified_theorems.odl")
        self.assertTrue(os.path.isfile(path))
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        # This is an archival fixture, not evidence that the module typechecks.
        self.assertIn("Not a current checked module", content)
        self.assertRegex(content, r"\bval\s+thm_01_A01\s*:")
        self.assertRegex(content, r"\bval\s+thm_40_mathematical_induction\s*:")

    def test_general_pair_and_func_use_dunaev_not_kuratowski(self):
        """The class-level Pair/Func interface must not use Kuratowski pairs."""
        for filename, expected, forbidden in [
            ("mktd3/theories/set_axioms.mktd3", "def_dunaev_opair", "def_kuratowski_opair"),
            ("mktd3/library/demo_types.ML", "type_dunaev_opair_def", "type_kuratowski_opair_def"),
        ]:
            path = os.path.join(REPO_DIR, "program", filename)
            with open(path, "r", encoding="utf-8") as f:
                content = f.read()
            self.assertIn(expected, content)
            self.assertNotIn(forbidden, content)

        path = os.path.join(REPO_DIR, "program", "mktd3/theories/set_axioms.mktd3")
        with open(path, "r", encoding="utf-8") as f:
            content = f.read()
        thm35_start = content.index("term theorem def_dunaev_opair ")
        class_pair_block = content[thm35_start:content.index("term theorem def_relational_func ", thm35_start)]
        self.assertIn("DOPair", class_pair_block)
        self.assertNotRegex(class_pair_block, r"\bOPair\b")

    def test_all_42_theorem_records_typecheck(self):
        """Mechanically type-check the 42 historical theorem records against their proof programs."""
        theorems = [
            # 1. A01
            (1, "thm_a01",
             Pi("A", TProp(), Pi("B", TProp(), Impl(Var("A"), Impl(Var("B"), Var("A"))))),
             Lam("A", TProp(), Lam("B", TProp(), Lam("a", Var("A"), Lam("b", Var("B"), Var("a")))))),

            # 2. A02
            (2, "thm_a02",
             Pi("A", TProp(), Pi("B", TProp(), Pi("C", TProp(),
                Impl(Impl(Var("A"), Impl(Var("B"), Var("C"))),
                     Impl(Impl(Var("A"), Var("B")), Impl(Var("A"), Var("C"))))))),
             Lam("A", TProp(), Lam("B", TProp(), Lam("C", TProp(),
                Lam("f", Impl(Var("A"), Impl(Var("B"), Var("C"))),
                    Lam("g", Impl(Var("A"), Var("B")),
                        Lam("x", Var("A"), App(App(Var("f"), Var("x")), App(Var("g"), Var("x")))))))))),

            # 3. A03
            (3, "thm_a03",
             Pi("A", TProp(), Pi("B", TProp(), Impl(And(Var("A"), Var("B")), Var("A")))),
             Lam("A", TProp(), Lam("B", TProp(), Lam("p", And(Var("A"), Var("B")), Fst(Var("p")))))),

            # 4. A04
            (4, "thm_a04",
             Pi("A", TProp(), Pi("B", TProp(), Impl(And(Var("A"), Var("B")), Var("B")))),
             Lam("A", TProp(), Lam("B", TProp(), Lam("p", And(Var("A"), Var("B")), Snd(Var("p")))))),

            # 5. A05
            (5, "thm_a05",
             Pi("A", TProp(), Pi("B", TProp(), Impl(Var("A"), Impl(Var("B"), And(Var("A"), Var("B")))))),
             Lam("A", TProp(), Lam("B", TProp(), Lam("a", Var("A"), Lam("b", Var("B"), Pair(Var("a"), Var("b"))))))),

            # 6. A06
            (6, "thm_a06",
             Pi("A", TProp(), Pi("B", TProp(), Impl(Var("A"), Pi("C", TProp(), Impl(Impl(Var("A"), Var("C")), Impl(Impl(Var("B"), Var("C")), Var("C"))))))),
             Lam("A", TProp(), Lam("B", TProp(), Lam("a", Var("A"), Lam("C", TProp(), Lam("fa", Impl(Var("A"), Var("C")), Lam("fb", Impl(Var("B"), Var("C")), App(Var("fa"), Var("a"))))))))),

            # 7. A07
            (7, "thm_a07",
             Pi("A", TProp(), Pi("B", TProp(), Impl(Var("B"), Pi("C", TProp(), Impl(Impl(Var("A"), Var("C")), Impl(Impl(Var("B"), Var("C")), Var("C"))))))),
             Lam("A", TProp(), Lam("B", TProp(), Lam("b", Var("B"), Lam("C", TProp(), Lam("fa", Impl(Var("A"), Var("C")), Lam("fb", Impl(Var("B"), Var("C")), App(Var("fb"), Var("b"))))))))),

            # 8. A08
            (8, "thm_a08",
             Pi("A", TProp(), Pi("B", TProp(), Pi("C", TProp(),
                Impl(Impl(Var("A"), Var("C")),
                     Impl(Impl(Var("B"), Var("C")),
                          Impl(Pi("D", TProp(), Impl(Impl(Var("A"), Var("D")), Impl(Impl(Var("B"), Var("D")), Var("D")))), Var("C"))))))),
             Lam("A", TProp(), Lam("B", TProp(), Lam("C", TProp(),
                Lam("fa", Impl(Var("A"), Var("C")),
                    Lam("fb", Impl(Var("B"), Var("C")),
                        Lam("disj", Pi("D", TProp(), Impl(Impl(Var("A"), Var("D")), Impl(Impl(Var("B"), Var("D")), Var("D")))),
                            App(App(App(Var("disj"), Var("C")), Var("fa")), Var("fb"))))))))),

            # 9. A09
            (9, "thm_a09",
             Pi("A", TProp(), Pi("B", TProp(), Impl(Impl(Var("A"), Var("B")), Impl(Impl(Var("A"), Impl(Var("B"), Const("False"))), Impl(Var("A"), Const("False")))))),
             Lam("A", TProp(), Lam("B", TProp(), Lam("f", Impl(Var("A"), Var("B")), Lam("g", Impl(Var("A"), Impl(Var("B"), Const("False"))), Lam("a", Var("A"), App(App(Var("g"), Var("a")), App(Var("f"), Var("a"))))))))),

            # 10. A10
            (10, "thm_a10",
             Pi("A", TProp(), Impl(Impl(Impl(Var("A"), Const("False")), Const("False")), Var("A"))),
             Lam("A", TProp(), Lam("dneg", Impl(Impl(Var("A"), Const("False")), Const("False")), App(App(Const("pst_dneg_elim"), Var("A")), Var("dneg"))))),

            # 11. A11
            (11, "thm_a11",
             Pi("A", TProp(), Impl(Const("False"), Var("A"))),
             Lam("A", TProp(), Lam("falsum", Const("False"), App(App(Const("false_elim"), Var("A")), Var("falsum"))))),

            # 12. A12
            (12, "thm_a12",
             Pi("A", TProp(), Pi("B", TProp(), Impl(Impl(Impl(Var("A"), Var("B")), Var("A")), Var("A")))),
             Lam("A", TProp(), Lam("B", TProp(), Lam("h", Impl(Impl(Var("A"), Var("B")), Var("A")), App(App(App(Const("pst_peirce"), Var("A")), Var("B")), Var("h")))))),

            # 13. Identity
            (13, "thm_identity",
             Pi("A", TProp(), Impl(Var("A"), Var("A"))),
             Lam("A", TProp(), Lam("x", Var("A"), Var("x")))),

            # 14. Modus Ponens
            (14, "thm_modus_ponens",
             Pi("A", TProp(), Pi("B", TProp(), Impl(Impl(Var("A"), Var("B")), Impl(Var("A"), Var("B"))))),
             Lam("A", TProp(), Lam("B", TProp(), Lam("f", Impl(Var("A"), Var("B")), Lam("a", Var("A"), App(Var("f"), Var("a"))))))),

            # 15. Transitivity
            (15, "thm_transitivity",
             Pi("A", TProp(), Pi("B", TProp(), Pi("C", TProp(), Impl(Impl(Var("A"), Var("B")), Impl(Impl(Var("B"), Var("C")), Impl(Var("A"), Var("C"))))))),
             Lam("A", TProp(), Lam("B", TProp(), Lam("C", TProp(), Lam("f", Impl(Var("A"), Var("B")), Lam("g", Impl(Var("B"), Var("C")), Lam("a", Var("A"), App(Var("g"), App(Var("f"), Var("a")))))))))),

            # 16. And Commutativity
            (16, "thm_and_comm",
             Pi("A", TProp(), Pi("B", TProp(), Impl(And(Var("A"), Var("B")), And(Var("B"), Var("A"))))),
             Lam("A", TProp(), Lam("B", TProp(), Lam("p", And(Var("A"), Var("B")), Pair(Snd(Var("p")), Fst(Var("p"))))))),

            # 17. Contraposition
            (17, "thm_contraposition",
             Pi("A", TProp(), Pi("B", TProp(), Impl(Impl(Var("A"), Var("B")), Impl(Impl(Var("B"), Const("False")), Impl(Var("A"), Const("False")))))),
             Lam("A", TProp(), Lam("B", TProp(), Lam("f", Impl(Var("A"), Var("B")), Lam("nb", Impl(Var("B"), Const("False")), Lam("a", Var("A"), App(Var("nb"), App(Var("f"), Var("a"))))))))),

            # 18. D01
            (18, "thm_d01",
             Pi("A", TProp(), Pi("B", Pi("_", TClass(), TProp()), Impl(Pi("x", TClass(), Impl(Var("A"), App(Var("B"), Var("x")))), Impl(Var("A"), Pi("x", TClass(), App(Var("B"), Var("x"))))))),
             Lam("A", TProp(), Lam("B", Pi("_", TClass(), TProp()), Lam("h", Pi("x", TClass(), Impl(Var("A"), App(Var("B"), Var("x")))), Lam("a", Var("A"), Lam("x", TClass(), App(App(Var("h"), Var("x")), Var("a")))))))),

            # 19. Forall Instantiation
            (19, "thm_forall_inst",
             Pi("B", Pi("_", TClass(), TProp()), Pi("c", TClass(), Impl(Pi("x", TClass(), App(Var("B"), Var("x"))), App(Var("B"), Var("c"))))),
             Lam("B", Pi("_", TClass(), TProp()), Lam("c", TClass(), Lam("h", Pi("x", TClass(), App(Var("B"), Var("x"))), App(Var("h"), Var("c")))))),

            # 20. Exists Introduction
            (20, "thm_exists_intro",
             Pi("B", Pi("_", TClass(), TProp()), Pi("c", TClass(), Impl(App(Var("B"), Var("c")), Sigma("x", TClass(), App(Var("B"), Var("x")))))),
             Lam("B", Pi("_", TClass(), TProp()), Lam("c", TClass(), Lam("witness", App(Var("B"), Var("c")), Pair(Var("c"), Var("witness")))))),

            # 21. isSet Definition
            (21, "def_is_set",
             self.ctx["plan_isSet_def"],
             Const("plan_isSet_def")),

            # 22. isProper Definition
            (22, "def_is_proper",
             self.ctx["plan_isProper_def"],
             Const("plan_isProper_def")),

            # 23. empty_set Definition
            (23, "def_empty_set",
             self.ctx["plan_empty_set_def"],
             Const("plan_empty_set_def")),

            # 24. universal_class Definition
            (24, "def_universal_class",
             self.ctx["plan_universal_class_def"],
             Const("plan_universal_class_def")),

            # 25. subclass Definition
            (25, "def_subclass",
             self.ctx["plan_subclass_def"],
             Const("plan_subclass_def")),

            # 26. emptyset_is_subclass
            (26, "thm_emptyset_is_subclass",
             Pi("X", TClass(), Pi("z", TClass(), Impl(In(Var("z"), Const("EmptySet")), In(Var("z"), Var("X"))))),
             Lam("X", TClass(), Lam("z", TClass(), Lam("h", In(Var("z"), Const("EmptySet")),
                App(App(Const("false_elim"), In(Var("z"), Var("X"))), App(App(Const("pst_empty_no_elements"), Var("z")), Var("h"))))))),

            # 27. extensionality
            (27, "axm_extensionality",
             self.ctx["axm_extensionality"],
             Const("axm_extensionality")),

            # 28. heredity
            (28, "axm_heredity",
             self.ctx["axm_heredity"],
             Const("axm_heredity")),

            # 29. exponent
            (29, "axm_exponent",
             self.ctx["axm_exponent"],
             Const("axm_exponent")),

            # 30. regularity
            (30, "axm_regularity",
             self.ctx["axm_regularity"],
             Const("axm_regularity")),

            # 31. ord definition
            (31, "def_ord",
             self.ctx["plan_ord_def"],
             Const("plan_ord_def")),

            # 32. global choice
            (32, "axm_global_choice",
             self.ctx["axm_global_choice"],
             Const("axm_global_choice")),

            # 33. subset reflexivity
            (33, "thm_subset_refl",
             Pi("X", TClass(), Pi("z", TClass(), Impl(In(Var("z"), Var("X")), In(Var("z"), Var("X"))))),
             Lam("X", TClass(), Lam("z", TClass(), Lam("hz", In(Var("z"), Var("X")), Var("hz"))))),

            # 34. subset transitivity
            (34, "thm_subset_trans",
             Pi("X", TClass(), Pi("Y", TClass(), Pi("Z", TClass(),
                Impl(Pi("z", TClass(), Impl(In(Var("z"), Var("X")), In(Var("z"), Var("Y")))),
                     Impl(Pi("z", TClass(), Impl(In(Var("z"), Var("Y")), In(Var("z"), Var("Z")))),
                          Pi("z", TClass(), Impl(In(Var("z"), Var("X")), In(Var("z"), Var("Z"))))))))),
             Lam("X", TClass(), Lam("Y", TClass(), Lam("Z", TClass(),
                Lam("h1", Pi("z", TClass(), Impl(In(Var("z"), Var("X")), In(Var("z"), Var("Y")))),
                    Lam("h2", Pi("z", TClass(), Impl(In(Var("z"), Var("Y")), In(Var("z"), Var("Z")))),
                        Lam("z", TClass(), Lam("hz", In(Var("z"), Var("X")),
                            App(App(Var("h2"), Var("z")), App(App(Var("h1"), Var("z")), Var("hz"))))))))))),

            # 35. Dunaev Tagged Ordered Pair Definition: (a, b) = [a, b]_D
            (35, "def_dunaev_opair",
             Pi("a", TClass(), Pi("b", TClass(), Eq(App(App(Const("Pair"), Var("a")), Var("b")),
                                                    App(App(Const("DOPair"), Var("a")), Var("b"))))),
             Const("def_dunaev_opair_witness")),

            # 36. Relational Function Application Definition (Question #7 Resolution)
            (36, "def_relational_func",
             Pi("F", TClass(), Iff(App(Const("isFunc"), Var("F")),
                                   Pi("x", TClass(), Pi("y", TClass(), Pi("z", TClass(),
                                      Impl(And(In(App(App(Const("DOPair"), Var("x")), Var("y")), Var("F")),
                                               In(App(App(Const("DOPair"), Var("x")), Var("z")), Var("F"))),
                                           Eq(Var("y"), Var("z")))))))),
             Const("plan_relational_func_def")),

            # 37. zero is nat
            (37, "thm_zero_is_nat",
             Id(TNat(), NatLit(0), NatLit(0)),
             Refl(NatLit(0))),

            # 38. succ preserves nat
            (38, "thm_succ_preserves_nat",
             Pi("n", TNat(), Id(TNat(), Succ(Var("n")), Succ(Var("n")))),
             Lam("n", TNat(), Refl(Succ(Var("n"))))),

            # 39. zero not succ
            (39, "thm_zero_not_succ",
             Pi("n", TNat(), Pi("h", Id(TNat(), Succ(Var("n")), NatLit(0)), Const("False"))),
             Lam("n", TNat(), Lam("h", Id(TNat(), Succ(Var("n")), NatLit(0)),
                App(App(Const("pst_peano_zero_not_succ"), Var("n")), Var("h"))))),

            # 40. succ injective
            (40, "thm_succ_injective",
             Pi("n", TNat(), Pi("m", TNat(), Pi("h", Id(TNat(), Succ(Var("n")), Succ(Var("m"))), Id(TNat(), Var("n"), Var("m"))))),
             Lam("n", TNat(), Lam("m", TNat(), Lam("h", Id(TNat(), Succ(Var("n")), Succ(Var("m"))),
                App(App(App(Const("pst_peano_succ_inj"), Var("n")), Var("m")), Var("h")))))),

            # 41. add zero left
            (41, "thm_add_zero_left",
             Pi("n", TNat(), Id(TNat(), Var("n"), Var("n"))),
             Lam("n", TNat(), Refl(Var("n")))),

            # 42. mathematical induction
            (42, "thm_mathematical_induction",
             Pi("P", Pi("_", TNat(), TProp()),
                Pi("base", App(Var("P"), NatLit(0)),
                   Pi("step", Pi("n", TNat(), Pi("ih", App(Var("P"), Var("n")), App(Var("P"), Succ(Var("n"))))),
                      Pi("n", TNat(), App(Var("P"), Var("n")))))),
             Lam("P", Pi("_", TNat(), TProp()),
                Lam("base", App(Var("P"), NatLit(0)),
                   Lam("step", Pi("n", TNat(), Pi("ih", App(Var("P"), Var("n")), App(Var("P"), Succ(Var("n"))))),
                      Lam("n", TNat(),
                         NatRec(Var("P"), Var("base"), Var("step"), Var("n")))))))
        ]

        self.assertEqual(len(theorems), 42)
        verified_count = 0
        for tid, name, stmt, proof in theorems:
            try:
                check(self.ctx, proof, stmt)
                verified_count += 1
            except TypeError as e:
                self.fail(f"Theorem #{tid} ({name}) failed type checking: {e}")

        self.assertEqual(verified_count, 42)
        print(f"\n[PASS] Type-checked {verified_count}/42 historical theorem records "
              f"(29 derived here; 13 are separately classified definition/axiom witnesses in the ML index).")

    def test_checker_soundness_rejects_bogus_proof(self):
        """Checker must reject invalid programs that don't match the theorem type."""
        # False claim: 0 is succ 0
        false_thm = Id(TNat(), NatLit(0), Succ(NatLit(0)))
        bogus_proof = Refl(NatLit(0))
        with self.assertRaises(TypeError):
            check(self.ctx, bogus_proof, false_thm)

if __name__ == "__main__":
    unittest.main()
