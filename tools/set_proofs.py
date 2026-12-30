#!/usr/bin/env python3
"""Proofs about sets, written in steps, turned into a theory file (.obt) over program/obt/zfct.obt.

  python3 tools/set_proofs.py texts/continuum_hypothesis/NAME.steps    # writes NAME.obt beside it
  python3 tools/set_proofs.py --only LEMMA FILE.steps                  # tries one proof, writes nothing

[WHY] zfct.obt has no terms for sets, so every pair, union or image is a variable with a formula about it, and a proof
written by hand is mostly instances and modus ponens. Here the author writes the statements and the steps that need an
idea, and `by` finds the rest. Nothing here is trusted: tools/check_texts.py checks the file that is written.

A file has these parts (# begins a comment; what stands before the first part and beside a part is copied):

  use FILE                               another .steps file, or an .obt file, which is only cited
  def NAME(x, y, P/1) := FORMULA         `def*`: always unfolded
  axiom NAME(P/1; x y) : FORMULA         something that a used .obt file has; nothing is written for it
  lemma NAME(P/1; x y) h: FORMULA; k: FORMULA |- FORMULA
    STEPS

Formulas: ∀x y∈a. ∃z. ¬ ∧ ∨ → ↔ ⊥ ∈ ∉ = ≠ ⊆ and NAME(x, y, [z. FORMULA]); names of formulas begin with a capital (or are those of zfct.obt).
Steps: take x y; assume h; have h: F by HINTS; have h: F { STEPS }; obtain x y h: F by HINTS; sep b h: x∈a. F;
cases h: F ∨ G by HINTS { STEPS } { STEPS }; contra h; and at the end `by HINTS`.
Hints: a lemma, LEMMA(a,b) for these sets as the first ones, LEMMA[x y. F] with its formulas, NAME of a definition to unfold,
and `only h k` to use these local facts and no others.

The search (`Search`): facts about constants only. A fact with ∀, → and so on becomes clauses; a clause all of whose
literals but one are refuted gives a fact; else one splits on a clause. An equation replaces a constant everywhere.
"""
import heapq
import itertools
import os
import re
import sys
import time

sys.setrecursionlimit(100000)
FALSE = ("false",)


class Problem(Exception):
    pass


# ---- formulas: ("in",s,t) ("eq",s,t) ("not",A) ("and",A,B) ("or",A,B) ("imp",A,B) ("iff",A,B) ("all",A) ("ex",A)
# ---- ("p",NAME,args) and FALSE. A term is a name (str), a bound variable (int, de Bruijn) or a variable of a clause
# ---- (("?",n)). An argument of ("p",..) may also be ("lam",n,A).

def inst(f, terms, k=0):
    """f with the outermost bound variables k, k+1, ... replaced: 0 by terms[0] and so on."""
    n = len(terms)

    def term(t, k):
        if isinstance(t, int):
            if t >= k + n:
                return t - n
            if t >= k:
                r = terms[t - k]
                return r + k if isinstance(r, int) else r
        return t

    def go(f, k):
        o = f[0]
        if o in ("in", "eq"):
            return (o, term(f[1], k), term(f[2], k))
        if o in ("and", "or", "imp", "iff"):
            return (o, go(f[1], k), go(f[2], k))
        if o == "not":
            return (o, go(f[1], k))
        if o in ("all", "ex"):
            return (o, go(f[1], k + 1))
        if o == "p":
            return (o, f[1], tuple(("lam", a[1], go(a[2], k + a[1])) if isinstance(a, tuple) and a[0] == "lam"
                                   else term(a, k) for a in f[2]))
        return f
    return go(f, k)


def rename(f, table):
    """f with free names or clause variables replaced by the table (values are names or clause variables)."""
    def term(t):
        return t if isinstance(t, int) else table.get(t, t)

    def go(f):
        o = f[0]
        if o in ("in", "eq"):
            return (o, term(f[1]), term(f[2]))
        if o in ("and", "or", "imp", "iff"):
            return (o, go(f[1]), go(f[2]))
        if o in ("not", "all", "ex"):
            return (o, go(f[1]))
        if o == "p":
            return (o, f[1], tuple(("lam", a[1], go(a[2])) if isinstance(a, tuple) and a[0] == "lam" else term(a)
                                   for a in f[2]))
        return f
    return go(f)


def abstract(f, names):
    """f under len(names) new binders; names[0] becomes the innermost bound variable."""
    def term(t, k):
        if isinstance(t, int):
            return t + len(names) if t >= k else t
        return names.index(t) + k if t in names else t

    def go(f, k):
        o = f[0]
        if o in ("in", "eq"):
            return (o, term(f[1], k), term(f[2], k))
        if o in ("and", "or", "imp", "iff"):
            return (o, go(f[1], k), go(f[2], k))
        if o == "not":
            return (o, go(f[1], k))
        if o in ("all", "ex"):
            return (o, go(f[1], k + 1))
        if o == "p":
            return (o, f[1], tuple(("lam", a[1], go(a[2], k + a[1])) if isinstance(a, tuple) and a[0] == "lam"
                                   else term(a, k) for a in f[2]))
        return f
    return go(f, 0)


FREE = {}


def free(f):
    """The free names and clause variables of f."""
    r = FREE.get(f)
    if r is None:
        o = f[0]
        if o in ("in", "eq"):
            r = frozenset(t for t in f[1:] if not isinstance(t, int))
        elif o == "p":
            r = frozenset().union(*[free(a[2]) if isinstance(a, tuple) and a[0] == "lam" else
                                    frozenset() if isinstance(a, int) else frozenset([a]) for a in f[2]])
        else:
            r = frozenset().union(*[free(a) for a in f[1:]])
        FREE[f] = r
    return r


def size(f):
    if f[0] == "p":
        return 1 + sum(size(a[2]) if isinstance(a, tuple) and a[0] == "lam" else 0 for a in f[2])
    return 1 + sum(size(a) for a in f[1:] if isinstance(a, tuple) and a and a[0] != "?")


def put_formulas(f, table):
    """f with formula parameters replaced: table NAME -> ("lam",n,A), where A has no loose bound variable."""
    def shift(a, by, k=0):
        if by == 0:
            return a

        def term(t, k):
            return t + by if isinstance(t, int) and t >= k else t

        def go(f, k):
            o = f[0]
            if o in ("in", "eq"):
                return (o, term(f[1], k), term(f[2], k))
            if o in ("and", "or", "imp", "iff"):
                return (o, go(f[1], k), go(f[2], k))
            if o == "not":
                return (o, go(f[1], k))
            if o in ("all", "ex"):
                return (o, go(f[1], k + 1))
            if o == "p":
                return (o, f[1], tuple(("lam", a[1], go(a[2], k + a[1])) if isinstance(a, tuple) and a[0] == "lam"
                                       else term(a, k) for a in f[2]))
            return f
        return go(a, k)

    def go(f, d):
        o = f[0]
        if o in ("and", "or", "imp", "iff"):
            return (o, go(f[1], d), go(f[2], d))
        if o == "not":
            return (o, go(f[1], d))
        if o in ("all", "ex"):
            return (o, go(f[1], d + 1))
        if o == "p":
            args = tuple(("lam", a[1], go(a[2], d + a[1])) if isinstance(a, tuple) and a[0] == "lam" else a
                         for a in f[2])
            if f[1] in table:
                _, n, body = table[f[1]]
                return inst(shift(body, d, n), [args[n - 1 - i] for i in range(n)])
            return (o, f[1], args)
        return f
    return go(f, 0)


# ---- reading ----

TOKEN = re.compile(r"\s*(?:#[^\n]*\n\s*)*(\|-|:=|[A-Za-z_][A-Za-z0-9_']*\*?|[0-9]+|.)", re.S)
RELATIONS = "∈∉=≠⊆"


def tokens(text):
    out, i = [], 0
    text = text + "\n"
    while i < len(text):
        m = TOKEN.match(text, i)
        if not m:
            break
        if m.group(1).strip():
            out.append(m.group(1))
        i = m.end()
    return out


class Definition:
    def __init__(self, name, params, body, always, written=True):
        self.name, self.params, self.body, self.always, self.written = name, params, body, always, written


class Lemma:
    def __init__(self, name, formulas, sets, premises, goal):
        self.name, self.formulas, self.sets, self.premises, self.goal = name, formulas, sets, premises, goal
        f = goal
        for _, h in reversed(premises):
            f = ("imp", h, f)
        for x in reversed(sets):
            f = ("all", abstract(f, [x]))
        self.fact = f


class Reader:
    def __init__(self, text, world):
        self.t, self.i, self.w, self.local = tokens(text), 0, world, {}

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else ""

    def next(self):
        self.i += 1
        return self.t[self.i - 1] if self.i <= len(self.t) else ""

    def want(self, s):
        if self.next() != s:
            self.i -= 1
            raise Problem(f"expected {s!r}, found {' '.join(self.t[max(0, self.i - 12):self.i + 6])!r}")

    def took(self, s):
        if self.peek() == s:
            self.i += 1
            return True
        return False

    def name(self):
        n = self.next()
        if not re.match(r"[A-Za-z_]", n):
            raise Problem(f"expected a name, found {' '.join(self.t[max(0, self.i - 12):self.i + 6])!r}")
        return n

    def formula(self, scope=()):
        a = self.implication(scope)
        if self.took("↔"):
            return ("iff", a, self.implication(scope))
        return a

    def implication(self, scope):
        a = self.disjunction(scope)
        return ("imp", a, self.implication(scope)) if self.took("→") else a

    def disjunction(self, scope):
        a = self.conjunction(scope)
        return ("or", a, self.disjunction(scope)) if self.took("∨") else a

    def conjunction(self, scope):
        a = self.unary(scope)
        return ("and", a, self.conjunction(scope)) if self.took("∧") else a

    def term(self, scope):
        n = self.name()
        for i, x in enumerate(reversed(scope)):
            if x == n:
                return i
        return n

    def unary(self, scope):
        s = self.peek()
        if s == "¬":
            self.next()
            return ("not", self.unary(scope))
        if s in ("∀", "∃"):
            self.next()
            names = [self.name()]
            while self.peek() not in ("∈", ".", ","):
                names.append(self.name())
            bound = self.term(scope) if self.took("∈") else None
            self.want(".")
            body = self.formula(tuple(scope) + tuple(names))
            for k in range(len(names) - 1, -1, -1):
                if bound is not None:
                    b = bound + k + 1 if isinstance(bound, int) else bound
                    body = ("imp" if s == "∀" else "and", ("in", 0, b), body)
                body = ("all" if s == "∀" else "ex", body)
            return body
        if s == "(":
            self.next()
            f = self.formula(scope)
            self.want(")")
            return f
        if s == "⊥":
            self.next()
            return FALSE
        if s[:1].isupper() or s in self.w.definitions:
            return self.predicate(scope)
        a = self.term(scope)
        r = self.next()
        if not r or r not in RELATIONS:
            raise Problem(f"expected a relation, found {' '.join(self.t[max(0, self.i - 12):self.i + 6])!r}")
        b = self.term(scope)
        if r == "⊆":
            return ("p", "Subset", (a, b))
        f = ("in" if r in "∈∉" else "eq", a, b)
        return ("not", f) if r in "∉≠" else f

    def predicate(self, scope):
        n = self.name()
        if n in self.local:
            kinds = [0] * self.local[n]
        elif n in self.w.definitions:
            kinds = [k for _, k in self.w.definitions[n].params]
        else:
            raise Problem(f"unknown formula {n}")
        args = []
        if kinds:
            self.want("(")
            for i, k in enumerate(kinds):
                if i:
                    self.want(",")
                args.append(self.abstraction(k, scope) if k else self.term(scope))
            self.want(")")
        return ("p", n, tuple(args))

    def abstraction(self, k, scope=()):
        if self.peek() == "[" and self.peek(2) == "]":
            self.next()
            f = self.abstraction(k, scope)
            self.want("]")
            return f
        if self.took("["):
            names = []
            while not self.took("."):
                names.append(self.name())
            f = self.formula(tuple(scope) + tuple(names))
            self.want("]")
            if len(names) != k:
                raise Problem(f"expected {k} variables, found {names}")
            return ("lam", k, f)
        n = self.name()
        known = n in self.local or n in self.w.definitions
        if not known:
            raise Problem(f"unknown formula {n}")
        return ("lam", k, ("p", n, tuple(range(k - 1, -1, -1))))

    def parameters(self):
        """(P/1 Q/2; x y) as (formula parameters, sets)."""
        formulas, sets = [], []
        if self.took("("):
            while not self.took(")"):
                if self.peek() in (";", ","):
                    self.next()
                    continue
                n = self.name()
                if self.took("/"):
                    formulas.append((n, int(self.next())))
                else:
                    sets.append(n)
        return formulas, sets


# ---- proof terms: ("h",name) ("mp",p,q) ("at",p,t) ("left",p) ("right",p) ("both",p,q) ("inl",B,p) ("inr",A,p)
# ---- ("some",A,t,p) ("refl",t) ("replace",A,p,q) ("assume",A,name,p) ("all",x,p) ("open",p,x,h,q)
# ---- ("cases",p,h,q,k,r) ("classical",A,p) ("lemma",Lemma,args); A in some and replace has one bound variable.

def hypotheses(p, out):
    """Adds each citation ("h",name) in p to the table out."""
    stack = [p]
    while stack:
        p = stack.pop()
        o = p[0]
        if o == "h":
            out[p[1]] = out.get(p[1], 0) + 1
        elif o in ("mp", "both"):
            stack += [p[1], p[2]]
        elif o in ("at", "left", "right"):
            stack.append(p[1])
        elif o in ("inl", "inr", "all", "classical"):
            stack.append(p[2])
        elif o in ("some", "assume"):
            stack.append(p[3])
        elif o == "replace":
            stack += [p[2], p[3]]
        elif o == "open":
            stack += [p[1], p[4]]
        elif o == "cases":
            stack += [p[1], p[3], p[5]]


def term_size(p):
    n, stack = 0, [p]
    while stack:
        p = stack.pop()
        n += 1
        if n > 60:
            return n
        stack += [a for a in p[1:] if isinstance(a, tuple) and a and a[0] in TERMS]
    return n


TERMS = {"h", "mp", "at", "left", "right", "both", "inl", "inr", "some", "refl", "replace", "assume", "open", "cases",
         "classical", "lemma"}  # "all" is left out: a formula begins so too, and the size need not be exact


class Printer:
    POOL = ["x", "y", "z", "u", "v", "w", "s", "t", "p", "q", "r"] + [f"x{i}" for i in range(1, 200)]

    def __init__(self, env=None):
        self.env = env or {}

    def formula(self, f, scope=(), avoid=None):
        avoid = free(f) | frozenset(scope) if avoid is None else avoid

        def term(t, scope):
            return scope[-1 - t] if isinstance(t, int) else t

        def fresh(scope):
            return next(x for x in self.POOL if x not in avoid and x not in scope)

        def go(f, scope):
            o = f[0]
            if o == "false":
                return "False"
            if o in ("in", "eq"):
                return f"({'In' if o == 'in' else 'Eq'} {term(f[1], scope)} {term(f[2], scope)})"
            if o == "not":
                return f"(Not {go(f[1], scope)})"
            if o in ("and", "or", "imp", "iff"):
                w = {"and": "And", "or": "Or", "imp": "Implies", "iff": "Iff"}[o]
                return f"({w} {go(f[1], scope)} {go(f[2], scope)})"
            if o in ("all", "ex"):
                x, b = fresh(scope), f[1]
                if b[0] == ("imp" if o == "all" else "and") and b[1][0] == "in" and b[1][1] == 0 and b[1][2] != 0:
                    w = "AllIn" if o == "all" else "ExIn"
                    return f"({w} {term(b[1][2], scope + (x,))} ({x}. {go(b[2], scope + (x,))}))"
                return f"({'All' if o == 'all' else 'Ex'} ({x}. {go(b, scope + (x,))}))"
            args = []
            for a in f[2]:
                if isinstance(a, tuple) and a[0] == "lam":
                    s, names = scope, []
                    for _ in range(a[1]):
                        names.append(fresh(s))
                        s = s + (names[-1],)
                    args.append("(" + " ".join(x + "." for x in names) + " " + go(a[2], s) + ")")
                else:
                    args.append(term(a, scope))
            return f"({f[1]} {' '.join(args)})" if args else f[1]
        return go(f, tuple(scope))

    def abstraction(self, f, n=1):
        names = [x for x in self.POOL if x not in free(f)][:n]
        return "(" + " ".join(x + "." for x in names) + " " + self.formula(f, tuple(names)) + ")"

    def term(self, p):
        o = p[0]
        if o == "h":
            return self.term(self.env[p[1]]) if p[1] in self.env else p[1]
        if o in ("mp", "at"):
            args, q = [], p
            while q[0] in ("mp", "at"):
                args.append(q[2])
                q = q[1]
                while q[0] == "h" and q[1] in self.env:
                    q = self.env[q[1]]
            if q[0] == "lemma":
                args.reverse()
                lemma, given = q[1], q[2]
                n = len(lemma.sets) + len(lemma.premises)
                shown = [self.abstraction(a[2], a[1]) for a in given]
                shown += [a if isinstance(a, str) else self.term(a) for a in args[:n]]
                s = f"({lemma.name} {' '.join(shown)})" if shown else lemma.name
                if len(args) < n:
                    raise Problem(f"{lemma.name} is cited without all its arguments")
                for a in args[n:]:
                    s = f"(at {s} {a})" if isinstance(a, str) else f"(mp {s} {self.term(a)})"
                return s
            return f"({o} {self.term(p[1])} {p[2] if o == 'at' else self.term(p[2])})"
        if o == "lemma":
            if len(p[1].sets) + len(p[1].premises):
                raise Problem(f"{p[1].name} is cited without its arguments")
            shown = [self.abstraction(a[2], a[1]) for a in p[2]]
            return f"({p[1].name} {' '.join(shown)})" if shown else p[1].name
        if o in ("left", "right"):
            return f"({o} {self.term(p[1])})"
        if o == "both":
            return f"(both {self.term(p[1])} {self.term(p[2])})"
        if o in ("inl", "inr"):
            return f"({o} {self.formula(p[1])} {self.term(p[2])})"
        if o == "some":
            return f"(some {self.abstraction(p[1])} {p[2]} {self.term(p[3])})"
        if o == "refl":
            return f"(refl {p[1]})"
        if o == "replace":
            return f"(replace {self.abstraction(p[1])} {self.term(p[2])} {self.term(p[3])})"
        if o == "assume":
            return f"(assume {self.formula(p[1])} ({p[2]}. {self.term(p[3])}))"
        if o == "all":
            return f"(all ({p[1]}. {self.term(p[2])}))"
        if o == "open":
            return f"(open {self.term(p[1])} ({p[2]}. {p[3]}. {self.term(p[4])}))"
        if o == "cases":
            return f"(cases {self.term(p[1])} ({p[2]}. {self.term(p[3])}) ({p[4]}. {self.term(p[5])}))"
        if o == "classical":
            return f"(classical {self.formula(p[1])} {self.term(p[2])})"
        raise Problem(o)


COUNTER = itertools.count(1)     # starts again with each lemma, so that a file is always written the same


def new_name(prefix):
    return f"{prefix}_{next(COUNTER)}"


def negation(f):
    return f[1] if f[0] == "not" else ("not", f)


# ---- clauses: (needs, plan). The clause gives a contradiction if each need is a fact. The plan says how.

def consume(f):
    """The views of a fact f: how it is used."""
    o = f[0]
    if o == "all":
        x = ("?", next(COUNTER))
        return [(n, ("at", x, p)) for n, p in consume(inst(f[1], [x]))]
    if o == "imp":
        rest = consume(f[2])
        return [(n + m, ("mp", p, q)) for n, p in provide(f[1]) for m, q in rest]
    if o == "and":
        return [(n, ("left", p)) for n, p in consume(f[1])] + [(n, ("right", p)) for n, p in consume(f[2])]
    if o == "iff":
        return consume(("and", ("imp", f[1], f[2]), ("imp", f[2], f[1])))
    if o == "or":
        right = consume(f[2])
        return [(n + m, ("cases", p, q)) for n, p in consume(f[1]) for m, q in right]
    if o == "not":
        return [(n, ("neg", p)) for n, p in provide(f[1])]
    if o == "false":
        return [((), ("absurd",))]
    return [((("not", f),), ("lit", f))]


def provide(f):
    """The views of a formula f that is to be proved."""
    o = f[0]
    if o == "and":
        right = provide(f[2])
        return [(n + m, ("both", p, q)) for n, p in provide(f[1]) for m, q in right]
    if o == "or":
        return [(n, ("inl", f[2], p)) for n, p in provide(f[1])] + [(n, ("inr", f[1], p)) for n, p in provide(f[2])]
    if o == "ex":
        x = ("?", next(COUNTER))
        return [(n, ("some", f[1], x, p)) for n, p in provide(inst(f[1], [x]))]
    if o == "false":
        return []
    return [((f,), ("plit", f))]


LOOK_AHEAD = 12
ANY = "any set"   # a need that every set of the search fulfils; no proof mentions it


class Search:
    def __init__(self, unfold, seconds):
        self.unfold, self.end, self.nodes = unfold, time.time() + seconds, 0

    # -- a proof of `goal` from facts [(formula, proof)]
    def prove(self, goal, facts):
        goal = self.unfold(goal)
        o = goal[0]
        if o == "all":
            c = new_name("a")
            return ("all", c, self.prove(inst(goal[1], [c]), facts))
        if o == "imp":
            h = new_name("h")
            return ("assume", goal[1], h, self.prove(goal[2], facts + [(goal[1], ("h", h))]))
        if o == "and":
            return ("both", self.prove(goal[1], facts), self.prove(goal[2], facts))
        if o == "iff":
            return self.prove(("and", ("imp", goal[1], goal[2]), ("imp", goal[2], goal[1])), facts)
        n = new_name("n")
        wanted = facts if goal == FALSE else facts + [(("not", goal), ("h", n))]
        for generations, splits in ((1, 1), (1, 4), (1, 9), (2, 6), (2, 12), (3, 12), (5, 16), (8, 20)):
            state = State(self, generations)
            for f, p in wanted:
                state.add(self.unfold(f), p)
            r, self.cut = None, False
            r = state.run(splits)
            if r is not None:
                return r if goal == FALSE else by_contradiction(goal, n, r)
            if not self.cut:
                break
        raise Problem("no proof found: the search is complete" if not self.cut else "no proof found")


def by_contradiction(goal, n, r):
    if r[0] == "mp" and r[1] == ("h", n):
        used = {}
        hypotheses(r[2], used)
        if n not in used:
            return r[2]
    return ("classical", goal, ("assume", ("not", goal), n, r))


def key(f):
    if f[0] == "not":
        return "not " + key(f[1])
    return f[0] if f[0] != "p" else "p " + f[1]


class State:
    def __init__(self, search, generations):
        self.s, self.generations = search, generations
        self.queue, self.known, self.index = [], {}, {}
        self.clauses, self.by_need, self.gen, self.trail, self.done, self.odd = [], {}, {}, [], set(), []
        self.seen = set()
        self.refuted, self.shallow = None, False

    def copy(self):
        c = State.__new__(State)
        c.s, c.generations = self.s, self.generations
        c.queue, c.known, c.index = list(self.queue), dict(self.known), {k: list(v) for k, v in self.index.items()}
        c.clauses, c.by_need = list(self.clauses), {k: list(v) for k, v in self.by_need.items()}
        c.gen, c.trail, c.done, c.odd = dict(self.gen), [], set(self.done), list(self.odd)
        c.refuted, c.shallow, c.seen = None, False, set(self.seen)
        return c

    def generation(self, f):
        return max((self.gen.get(t, 0) for t in free(f)), default=0)

    def add(self, f, p):
        if self.refuted is not None:
            return
        if f == FALSE:
            self.refuted = p
            return
        if f in self.known or (f[0] == "eq" and f[1] == f[2]):
            return
        heapq.heappush(self.queue, (self.generation(f), size(f), next(COUNTER), f, p))

    def derive(self, f, p):
        """A derived fact gets a name, so that its proof is written once."""
        if f == FALSE:
            self.refuted = p
            return
        if f in self.known or (f[0] == "eq" and f[1] == f[2]):
            return
        h = new_name("h")
        self.trail.append(("let", h, f, p))
        self.add(f, ("h", h))

    # -- the loop
    def run(self, splits):
        while True:
            while self.queue and self.refuted is None:
                _, _, _, f, p = heapq.heappop(self.queue)
                self.s.nodes += 1
                if time.time() > self.s.end:
                    raise Problem("no proof found in time")
                if f not in self.known:
                    self.process(f, p)
            if self.refuted is not None:
                return self.close(self.refuted)
            if self.shallow or splits == 0:
                self.s.cut = True
                return None
            choice = self.choose_split()
            if choice is None:
                return None
            return self.split(choice, splits - 1)

    def process(self, f, p):
        self.known[f] = p
        k = key(f)
        for t in free(f):
            if t not in self.seen:
                self.seen.add(t)
                mark = ("p", ANY, (t,))
                self.known[mark] = None
                self.remember(mark, "p " + ANY)
                self.match_fact(mark, None, "p " + ANY)
                if self.refuted is not None:
                    return
        n = negation(f)
        if n in self.known:
            self.refuted = ("mp", p, self.known[n]) if f[0] == "not" else ("mp", self.known[n], p)
            return
        o = f[0]
        if o == "and":
            self.derive(f[1], ("left", p))
            self.derive(f[2], ("right", p))
            return
        if o == "eq":
            self.substitute(f, p)
            return
        if o == "ex":
            if f in self.done or self.witnessed(f[1]):
                self.remember(f, k)
                self.match_fact(f, p, k)
                return
            self.done.add(f)
            g = self.generation(f) + 1
            if g > self.generations:
                self.s.cut = True
                return
            c, h = new_name("c"), new_name("h")
            self.gen[c] = g
            self.trail.append(("open", h, c, p))
            self.add(inst(f[1], [c]), ("h", h))
            self.remember(f, k)
            self.match_fact(f, p, k)
            return
        if o == "not":
            a = f[1]
            if a[0] == "eq":
                if a[1] == a[2]:
                    self.refuted = ("mp", p, ("refl", a[1]))
                    return
                turned = ("not", ("eq", a[2], a[1]))
                if turned not in self.known:
                    h = new_name("h")
                    q = ("assume", turned[1], h, ("mp", p, ("replace", ("eq", 0, a[2]), ("h", h), ("refl", a[2]))))
                    self.known[turned] = q
                    self.remember(turned, k)
                    if self.refuted is None:
                        self.match_fact(turned, q, k)
            elif a[0] == "not":
                self.derive(a[1], ("classical", a[1], p))
                return
            elif a[0] == "all":
                g = self.generation(f) + 1
                if f in self.done:
                    return
                if g > self.generations:
                    self.s.cut = True
                    return
                self.done.add(f)
                c, h = new_name("c"), new_name("h")
                self.gen[c] = g
                b = inst(a[1], [c])
                self.trail.append(("not all", h, c, b, p))
                self.add(("not", b), ("h", h))
                self.remember(f, k)
                self.match_fact(f, p, k)
                return
            elif a[0] == "imp":
                h, h2 = new_name("h"), new_name("h")
                self.trail.append(("not imp", h, h2, a[1], a[2], p))
                self.add(a[1], ("h", h))
                self.add(("not", a[2]), ("h", h2))
                self.remember(f, k)
                self.match_fact(f, p, k)
                return
            elif a[0] == "iff":
                self.odd.append((f, p))
                self.remember(f, k)
                self.match_fact(f, p, k)
                return
        self.remember(f, k)
        literal = o in ("in", "p") or (o == "not" and f[1][0] in ("in", "p", "eq"))
        if not literal:
            for needs, plan in consume(f):
                self.new_clause(needs, plan, p)
                if self.refuted is not None:
                    return
        self.match_fact(f, p, k)

    def remember(self, f, k):
        self.index.setdefault(k, []).append(f)

    def witnessed(self, body):
        """Is (Ex body) shown already by a constant? Only for bodies that are conjunctions of facts."""
        x = ("?", 0)
        parts, stack = [], [inst(body, [x])]
        while stack:
            f = stack.pop()
            if f[0] == "and":
                stack += [f[2], f[1]]
            else:
                parts.append(f)
        parts.sort(key=lambda f: x not in free(f))
        for sigma, _ in self.join(parts, {}, 0):
            return True
        return False

    def new_clause(self, needs, plan, p):
        if not needs:
            self.refuted = self.build(plan, p, {}, {}, None)
            return
        # [WHY] A variable that only quantified needs mention is tried with every set: there is no literal to bind it.
        bound = [t for n in needs if n[-1][0] in ("in", "p") or n[0] in ("in", "p", "eq") or n[-1][0] == "eq"
                 for t in free(n)]
        rest = {t for n in needs for t in free(n) if isinstance(t, tuple)}.difference(bound)
        needs = needs + tuple(("p", ANY, (t,)) for t in sorted(rest))
        clause = (needs, plan, p)
        self.clauses.append(clause)
        for n in set(key(n) for n in needs):
            self.by_need.setdefault(n, []).append(clause)
        self.fire(clause, needs, {})

    def match_fact(self, f, p, k):
        for clause in list(self.by_need.get(k, ())):
            for i, n in enumerate(clause[0]):
                if key(n) == k:
                    sigma = match(n, f, {})
                    if sigma is not None:
                        self.fire(clause, clause[0][:i] + clause[0][i + 1:], sigma)
                        if self.refuted is not None:
                            return

    def fire(self, clause, needs, sigma):
        if time.time() > self.s.end:
            raise Problem("no proof found in time")
        for s, left in list(self.join(list(needs), sigma, 1)):
            if self.refuted is not None:
                return
            if not left:
                self.refuted = self.build(clause[1], clause[2], s, {}, None)
                return
            n = put(left[0], s)
            if any(isinstance(t, tuple) for t in free(n)):
                continue
            new = negation(n)
            if new in self.known:
                continue
            self.derive(new, self.conclusion(clause, s, n))

    def join(self, needs, sigma, missing):
        """All ways to find the needs among the facts, except at most `missing` of them."""
        if not needs:
            yield sigma, []
            return
        best, cost = 0, None
        for i, n in enumerate(needs):
            n = put(n, sigma)
            open_ = sum(1 for t in free(n) if isinstance(t, tuple))
            c = -1 if open_ == 0 else (0 if n[0] == "eq" else len(self.index.get(key(n), ())) + 1)
            if cost is None or c < cost:
                best, cost = i, c
        n, rest = put(needs[best], sigma), needs[:best] + needs[best + 1:]
        if cost == -1:
            if n in self.known or (n[0] == "eq" and n[1] == n[2]):
                yield from self.join(rest, sigma, missing)
            elif missing and negation(n) not in self.known:
                for s, left in self.join(rest, sigma, missing - 1):
                    yield s, left + [n]
            return
        if n[0] == "eq" and n[1] != n[2]:
            a, b = (n[1], n[2]) if isinstance(n[1], tuple) else (n[2], n[1])
            s = {k: (b if v == a else v) for k, v in sigma.items()}
            s[a] = b
            yield from self.join(rest, s, missing)
        else:
            for f in list(self.index.get(key(n), ())):
                s = match(n, f, sigma)
                if s is not None:
                    yield from self.join(rest, s, missing)
        if missing and rest:
            for s, left in self.join(rest, sigma, missing - 1):
                m = put(n, s)
                if not any(isinstance(t, tuple) for t in free(m)):
                    if m not in self.known and negation(m) not in self.known:
                        yield s, left + [m]

    # -- proofs from clauses
    def conclusion(self, clause, sigma, n):
        """The proof of negation(n) from the clause, all of whose other needs are facts."""
        _, plan, p = clause
        if n[0] == "not" and self.is_goal_literal(plan, sigma, n[1]):
            return self.build(plan, p, sigma, {}, n[1])
        h = new_name("h")
        r = self.build(plan, p, sigma, {n: ("h", h)}, None)
        if n[0] == "not":
            return by_contradiction(n[1], h, r)
        return ("assume", n, h, r)

    def is_goal_literal(self, plan, sigma, f):
        """Does the path of the plan end in the literal f (and f is not needed for a premise)?"""
        o = plan[0]
        if o == "lit":
            return put(plan[1], sigma) == f
        if o in ("at", "mp"):
            return self.is_goal_literal(plan[2], sigma, f)
        if o in ("left", "right"):
            return self.is_goal_literal(plan[1], sigma, f)
        if o == "cases":
            return self.is_goal_literal(plan[1], sigma, f) or self.is_goal_literal(plan[2], sigma, f)
        return False

    def build(self, plan, p, sigma, extra, goal, leaf=None):
        """The proof that the plan describes: of `goal`, or of False if goal is None. `extra` has facts that are only
        assumed; `leaf(formula, proof or None)` proves what the split leaves open."""
        def value(t):
            t = sigma.get(t, t)
            while isinstance(t, tuple) and t in sigma:
                t = sigma[t]
            return t if isinstance(t, str) else self.some_constant()

        def wrap(r):
            return r if goal is None else by_contradiction(goal, new_name("n"), r)

        def fact(f):
            if f in extra:
                return extra[f]
            if f in self.known:
                return self.known[f]
            if f[0] == "eq" and f[1] == f[2]:
                return ("refl", f[1])
            return None

        def use(plan, p):
            o = plan[0]
            if o == "at":
                return use(plan[2], ("at", p, value(plan[1])))
            if o == "mp":
                return use(plan[2], ("mp", p, show(plan[1])))
            if o in ("left", "right"):
                return use(plan[1], (o, p))
            if o == "cases":
                h, k = new_name("h"), new_name("h")
                return ("cases", p, h, use(plan[1], ("h", h)), k, use(plan[2], ("h", k)))
            if o == "neg":
                return wrap(("mp", p, show(plan[1])))
            if o == "absurd":
                return wrap(p)
            f = put(plan[1], sigma)
            if f == goal:
                return p
            n = fact(("not", f))
            if n is None:
                return leaf(f, p)
            return wrap(("mp", n, p))

        def show(plan):
            o = plan[0]
            if o == "both":
                return ("both", show(plan[1]), show(plan[2]))
            if o in ("inl", "inr"):
                return (o, ground(plan[1]), show(plan[2]))
            if o == "some":
                return ("some", ground(plan[1]), value(plan[2]), show(plan[3]))
            f = put(plan[1], sigma)
            q = fact(f)
            if q is None:
                return leaf(f, None)
            return q

        def ground(f):
            return rename(f, {t: value(t) for t in free(f) if isinstance(t, tuple)})
        return use(plan, p)

    def some_constant(self):
        for f in self.known:
            for t in free(f):
                if isinstance(t, str):
                    return t
        raise Problem("no set is at hand")

    # -- splitting
    def splits_at_hand(self):
        """The cheapest splits: ("iff", f, p) and ("clause", clause, sigma, needs left open)."""
        out = []
        for f, p in self.odd:
            if f not in self.done:
                out.append(((2, self.generation(f), size(f), len(out)), ("iff", f, p)))
        for clause in self.clauses:
            for missing in (2, 3, 4):
                found = False
                for s, left in self.join(list(clause[0]), {}, missing):
                    if len(left) < 2 or any(isinstance(t, tuple) for m in left for t in free(m)):
                        continue
                    if any(negation(m) in self.known for m in left):
                        continue
                    cost = (len(left), max(self.generation(m) for m in left), sum(size(m) for m in left), len(out))
                    out.append((cost, ("clause", clause, s, left)))
                    found = True
                if found:
                    break
            if time.time() > self.s.end:
                raise Problem("no proof found in time")
        out.sort(key=lambda entry: entry[0])
        return [choice for _, choice in out]

    def choose_split(self):
        """[WHY] Among the first splits, one that closes a branch at once costs nothing; else the cheapest one."""
        choices = self.splits_at_hand()
        if len(choices) > 1:
            cut = self.s.cut
            for choice in choices[:LOOK_AHEAD]:
                if choice[0] == "iff":
                    a, b = choice[1][1][1], choice[1][1][2]
                    cases = [(a, negation(b)), (b, negation(a))]
                else:
                    cases = [(negation(m),) for m in choice[3]]
                for facts in cases:
                    c = self.copy()
                    c.shallow = True
                    for f in facts:
                        c.add(f, ("h", "look"))
                    if c.run(0) is not None:
                        self.s.cut = cut
                        return choice
            self.s.cut = cut
        return choices[0] if choices else None

    def branch(self, facts, splits):
        """Refutes this state with more facts [(formula, name)]; also says whether the names are used."""
        c = self.copy()
        for f, h in facts:
            c.add(f, ("h", h))
        r = c.run(splits)
        if r is None:
            return None, False
        used = {}
        hypotheses(r, used)
        return r, any(h in used for _, h in facts)

    def split(self, choice, splits):
        if choice[0] == "iff":
            _, f, p = choice
            a, b = f[1][1], f[1][2]
            self.done.add(f)
            parts = []
            for x, y in ((a, b), (b, a)):
                h, k = new_name("h"), new_name("h")
                r, used = self.branch([(x, h), (negation(y) if y[0] == "not" else ("not", y), k)], splits)
                if r is None:
                    return None
                if not used:
                    return self.close(r)
                if y[0] == "not":
                    q = ("assume", y[1], k, r)
                elif y == FALSE:
                    q = r
                else:
                    q = by_contradiction(y, k, r)
                parts.append(("assume", x, h, q))
            return self.close(("mp", p, ("both", parts[0], parts[1])))
        _, clause, sigma, left = choice
        results = {}
        for m in left:
            h = new_name("h")
            r, used = self.branch([(negation(m), h)], splits)
            if r is None:
                return None
            if not used:
                return self.close(r)
            results[m] = (h, r)

        def leaf(f, p):
            if p is not None:   # a literal f of the clause: its need is ("not", f)
                h, r = results[("not", f)]
                return replace_hypothesis(r, h, f, p)
            h, r = results[f]
            if f[0] == "not":
                return ("assume", f[1], h, r)
            return by_contradiction(f, h, r)
        return self.close(self.build(clause[1], clause[2], sigma, {}, None, leaf))

    # -- equations
    def substitute(self, f, p):
        a, b = f[1], f[2]
        if (self.gen.get(a, 0), a.startswith("c"), a) < (self.gen.get(b, 0), b.startswith("c"), b):
            old, new = b, a
            e = ("replace", ("eq", 0, a), p, ("refl", a))       # b = a
        else:
            old, new, e = a, b, p                               # a = b
        h = new_name("h")
        self.trail.append(("let", h, ("eq", old, new), e))
        e = ("h", h)
        table = {old: new}
        self.seen = set()
        facts = [(f2, p2) for f2, p2 in self.known.items() if f2 != f and p2 is not None] + [entry[3:] for entry in self.queue]
        self.queue, self.known, self.index, self.clauses, self.by_need = [], {}, {}, [], {}
        odd_done = {rename(d, table) for d in self.done}
        self.done, self.odd = odd_done, []
        for f2, p2 in facts:
            if old in free(f2):
                g = rename(f2, table)
                if g[0] == "eq" and g[1] == g[2]:
                    continue
                self.derive(g, ("replace", abstract(f2, [old]), e, p2))
                if self.refuted is not None:
                    return
            else:
                self.add(f2, p2)

    # -- the proof of False, with what the trail has collected
    def close(self, r):
        used = {}
        hypotheses(r, used)
        for step in reversed(self.trail):
            if step[0] == "let":
                _, h, f, p = step
                n = used.get(h, 0)
                if n == 0:
                    continue
                if n == 1 or term_size(p) <= 6:
                    r = replace_hypothesis(r, h, f, p, inline=True)
                    q = {}
                    hypotheses(p, q)
                    for k, m in q.items():
                        used[k] = used.get(k, 0) + n * m
                else:
                    r = ("mp", ("assume", f, h, r), p)
                    hypotheses(p, used)
            elif step[0] == "open":
                _, h, c, p = step
                if h in used:
                    r = ("open", p, c, h, r)
                    hypotheses(p, used)
            elif step[0] == "not all":
                _, h, c, b, p = step
                if h in used:
                    r = ("mp", p, ("all", c, by_contradiction(b, h, r)))
                    hypotheses(p, used)
            else:
                _, h, h2, a, b, p = step
                if h in used or h2 in used:
                    r = ("mp", p, ("assume", a, h, r if b == FALSE else by_contradiction(b, h2, r)))
                    hypotheses(p, used)
        return r


def replace_hypothesis(r, h, f, p, inline=False):
    """r with the proof p for the hypothesis h, by a cut if h occurs often and p is long."""
    used = {}
    hypotheses(r, used)
    if not inline and used.get(h, 0) > 1 and term_size(p) > 6:
        return ("mp", ("assume", f, h, r), p)

    def go(r):
        if r == ("h", h):
            return p
        o = r[0]
        if o in ("mp", "both"):
            return (o, go(r[1]), go(r[2]))
        if o in ("at",):
            return (o, go(r[1]), r[2])
        if o in ("left", "right"):
            return (o, go(r[1]))
        if o in ("inl", "inr", "all", "classical"):
            return (o, r[1], go(r[2]))
        if o in ("some", "assume"):
            return (o, r[1], r[2], go(r[3]))
        if o == "replace":
            return (o, r[1], go(r[2]), go(r[3]))
        if o == "open":
            return (o, go(r[1]), r[2], r[3], go(r[4]))
        if o == "cases":
            return (o, go(r[1]), r[2], go(r[3]), r[4], go(r[5]))
        return r
    return go(r) if h in used else r


def put(f, sigma):
    if not sigma:
        return f
    f2 = rename(f, sigma)
    while f2 != f and any(isinstance(t, tuple) and t in sigma for t in free(f2)):
        f, f2 = f2, rename(f2, sigma)
    return f2


def match(pattern, f, sigma):
    """sigma, extended so that the pattern becomes f, or None."""
    s = dict(sigma)

    def term(a, b):
        while isinstance(a, tuple) and a in s:
            a = s[a]
        if isinstance(a, tuple):
            if isinstance(b, int):
                return False
            s[a] = b
            return True
        return a == b

    def go(a, b):
        if a[0] != b[0]:
            return False
        o = a[0]
        if o in ("in", "eq"):
            return term(a[1], b[1]) and term(a[2], b[2])
        if o in ("and", "or", "imp", "iff"):
            return go(a[1], b[1]) and go(a[2], b[2])
        if o in ("not", "all", "ex"):
            return go(a[1], b[1])
        if o == "p":
            if a[1] != b[1]:
                return False
            for x, y in zip(a[2], b[2]):
                if isinstance(x, tuple) and x[0] == "lam":
                    if not go(x[2], y[2]):
                        return False
                elif not term(x, y):
                    return False
        return True
    return s if go(pattern, f) else None


# ---- files ----

STEP_WORDS = ("take", "assume", "have", "obtain", "sep", "cases", "contra", "by")


class World:
    def __init__(self):
        self.definitions, self.lemmas, self.files = {}, {}, set()

    def unfolder(self, names):
        names = set(names) | {n for n, d in self.definitions.items() if d.always}
        cache = {}

        def go(f):
            r = cache.get(f)
            if r is None:
                o = f[0]
                if o in ("and", "or", "imp", "iff"):
                    r = (o, go(f[1]), go(f[2]))
                elif o in ("not", "all", "ex"):
                    r = (o, go(f[1]))
                elif o == "p":
                    args = tuple(("lam", a[1], go(a[2])) if isinstance(a, tuple) and a[0] == "lam" else a
                                 for a in f[2])
                    if f[1] in names:
                        r = go(self.unfolded(f[1], args))
                    else:
                        r = (o, f[1], args)
                else:
                    r = f
                cache[f] = r
            return r
        return go

    def unfolded(self, name, args):
        d = self.definitions[name]
        sets = [x for x, k in d.params if not k]
        # [WHY] The arguments may have loose bound variables, so the parameters become binders first.
        table = {x: a for (x, k), a in zip(d.params, args) if k}
        body = abstract(d.body, sets[::-1])
        values = [a for (x, k), a in zip(d.params, args) if not k][::-1]
        if table:
            n = len(sets)
            marks = {x: ("lam", a[1], lift(a[2], n, a[1])) for x, a in table.items()}
            body = put_formulas(body, marks)
        return inst(body, values)


def lift(f, by, k):
    """f with its loose bound variables from k on raised."""
    return abstract(f, [f"\0{i}" for i in range(by)]) if k == 0 else _lift(f, by, k)


def _lift(f, by, k):
    def term(t, k):
        return t + by if isinstance(t, int) and t >= k else t
    o = f[0]
    if o in ("in", "eq"):
        return (o, term(f[1], k), term(f[2], k))
    if o in ("and", "or", "imp", "iff"):
        return (o, _lift(f[1], by, k), _lift(f[2], by, k))
    if o == "not":
        return (o, _lift(f[1], by, k))
    if o in ("all", "ex"):
        return (o, _lift(f[1], by, k + 1))
    if o == "p":
        return (o, f[1], tuple(("lam", a[1], _lift(a[2], by, k + a[1])) if isinstance(a, tuple) and a[0] == "lam"
                               else term(a, k) for a in f[2]))
    return f


class Proof:
    """The steps of one lemma, read and proved in one pass."""

    def __init__(self, reader, world, seconds, log):
        self.r, self.w, self.seconds, self.log = reader, world, seconds, log

    def hints(self):
        """(lemma facts, names to unfold, local facts or None)"""
        r, facts, unfold, only = self.r, [], [], None
        while re.match(r"[A-Za-z_]", r.peek()) and r.peek() not in STEP_WORDS + ("lemma", "def", "def*", "axiom", "use"):
            n = r.next()
            if n == "only":
                only = []
            elif n in self.context:
                if only is None:
                    raise Problem(f"{n} is a local fact, which are all used; write `only` first")
                only.append(n)
            elif n in self.w.definitions:
                unfold.append(n)
            elif n in self.w.lemmas:
                lemma, given = self.w.lemmas[n], []
                f = lemma.fact
                while r.peek() == "[" or (len(given) < len(lemma.formulas) and r.peek() in r.local):
                    given.append(r.abstraction(lemma.formulas[len(given)][1]))
                if len(given) != len(lemma.formulas):
                    raise Problem(f"{n} needs {len(lemma.formulas)} formulas")
                if given:
                    f = put_formulas(f, {x: g for (x, _), g in zip(lemma.formulas, given)})
                p = ("lemma", lemma, tuple(given))
                if r.took("("):
                    while not r.took(")"):
                        r.took(",")
                        x = r.name()
                        f, p = inst(f[1], [x]), ("at", p, x)
                facts.append((f, p))
            else:
                raise Problem(f"unknown hint {n}")
        return facts, unfold, only

    def auto(self, goal, ctx, what):
        self.context = ctx
        facts, unfold, only = self.hints()
        local = [(f, ("h", h)) for h, f in ctx.items() if only is None or h in only]
        start = time.time()
        search = Search(self.w.unfolder(unfold), self.seconds)
        try:
            p = search.prove(goal, local + facts)
        except Problem as e:
            raise Problem(f"{what}: {e}\n  goal: {Printer().formula(goal)}") from None
        t = time.time() - start
        if t > 2:
            self.log(f"    {what}: {t:.1f} s")
        return p

    def steps(self, goal, ctx, closing):
        """Proves goal; reads up to and with the closing brace, or to the last `by`."""
        r, w = self.r, self.w
        word = r.next()
        if word == "by":
            p = self.auto(goal, ctx, "by")
            if closing:
                r.want("}")
            return p
        if word == "take":
            names = []
            while r.peek() not in STEP_WORDS:
                names.append(r.name())
            for x in names:
                goal = self.head(goal, "all")
                goal = inst(goal[1], [x])
            p = self.steps(goal, ctx, closing)
            for x in reversed(names):
                p = ("all", x, p)
            return p
        if word == "assume":
            names, ctx, made = [], dict(ctx), []
            while r.peek() not in STEP_WORDS:
                names.append(r.name())
            for h in names:
                goal = self.head(goal, "imp")
                ctx[h] = goal[1]
                made.append((h, goal[1]))
                goal = goal[2]
            p = self.steps(goal, ctx, closing)
            for h, f in reversed(made):
                p = ("assume", f, h, p)
            return p
        if word == "have":
            h = r.name()
            r.want(":")
            f = r.formula()
            if r.took("{"):
                q = self.steps(f, ctx, True)
            else:
                r.want("by")
                q = self.auto(f, ctx, h)
            p = self.steps(goal, {**ctx, h: f}, closing)
            return ("mp", ("assume", f, h, p), q)
        if word == "obtain":
            names = [r.name()]
            while r.peek() != ":":
                names.append(r.name())
            h = names.pop()
            r.want(":")
            f = r.formula()
            g = f
            chain = [f]
            for x in reversed(names):
                g = ("ex", abstract(g, [x]))
                chain.append(g)
            if r.took("{"):
                q = self.steps(g, ctx, True)
            else:
                r.want("by")
                q = self.auto(g, ctx, h)
            p = self.steps(goal, {**ctx, h: f}, closing)
            marks = [h] + [new_name("h") for _ in names[1:]]     # the innermost first
            for i, x in enumerate(reversed(names)):
                p = ("open", ("h", marks[i + 1]) if i + 1 < len(names) else q, x, marks[i], p)
            return p
        if word == "sep":
            b, h = r.name(), r.name()
            r.want(":")
            x = r.name()
            r.want("∈")
            a = r.name()
            r.want(".")
            body = r.formula((x,))
            lemma = w.lemmas["separation"]
            fact = put_formulas(lemma.fact, {"P": ("lam", 1, body)})
            fact = inst(inst(fact[1], [a])[1], [b])
            p = self.steps(goal, {**ctx, h: fact}, closing)
            return ("open", ("at", ("lemma", lemma, (("lam", 1, body),)), a), b, h, p)
        if word == "cases":
            h = r.name()
            r.want(":")
            f = r.formula()
            if f[0] != "or":
                raise Problem("cases needs a disjunction")
            r.want("by")
            q = self.auto(f, ctx, h)
            r.want("{")
            p1 = self.steps(goal, {**ctx, h: f[1]}, True)
            r.want("{")
            p2 = self.steps(goal, {**ctx, h: f[2]}, True)
            if closing:
                r.want("}")
            return ("cases", q, h, p1, h, p2)
        if word == "contra":
            h = r.name()
            p = self.steps(FALSE, {**ctx, h: ("not", goal)}, closing)
            return by_contradiction(goal, h, p)
        raise Problem(f"unknown step {word!r} at {' '.join(r.t[max(0, r.i - 12):r.i + 6])!r}")

    def head(self, goal, kind):
        while goal[0] == "p" and goal[1] in self.w.definitions:
            goal = self.w.unfolded(goal[1], goal[2])
        if goal[0] == "not" and kind == "imp":
            goal = ("imp", goal[1], FALSE)
        if goal[0] != kind:
            raise Problem(f"the goal is not of this form: {Printer().formula(goal)}")
        return goal


def wrap(text, width=118):
    """Breaks a long term at blanks; every line but the first is indented."""
    lines = []
    for line in text.split("\n"):
        first = True
        while len(line) > width:
            cut = line.rfind(" ", 0, width)
            if cut < 8:
                break
            lines.append(line[:cut])
            line, first = "  " + line[cut + 1:], False
        lines.append(line)
    return "\n".join(lines)


def read_file(path, world, out, only=None, seconds=20, log=print):
    """Reads one .steps file into the world; with a list `out`, proves its lemmas and adds the text of the .obt file."""
    path = os.path.abspath(path)
    if path in world.files:
        return
    world.files.add(path)
    with open(path, encoding="utf-8") as f:
        read_parts(f.read(), path, world, out, only, seconds, log)


def read_parts(text, path, world, out, only, seconds, log):
    parts = re.split(r"(?m)^(?=(?:use|def\*?|axiom|lemma)\s)", text)
    comment = parts[0]
    failed = []
    for part in parts[1:]:
        # comment lines at the end of a part belong to the next one
        body = part.rstrip("\n").split("\n")
        cut = len(body)
        while cut and (not body[cut - 1].strip() or body[cut - 1].startswith("#")):
            cut -= 1
        follows = "\n".join(body[cut:]).strip("\n")
        part = "\n".join(body[:cut])
        kind = part.split(None, 1)[0]
        shown = comment.strip("\n")
        if out is not None and shown:
            out.append("\n" + shown if out else shown)
        comment = follows
        if kind == "use":
            name = part.split(None, 1)[1].split("#")[0].strip()
            if out is not None:
                out.append(f'use "{re.sub(".steps$", ".obt", name)}";')
            if os.path.basename(name) == "zfct.obt":
                read_parts(ZFCT, path, world, None, only, seconds, log)
            elif name.endswith(".steps"):
                read_file(os.path.join(os.path.dirname(path), name), world, None, seconds=seconds, log=log)
            continue
        r = Reader(part, world)
        r.next()
        name = r.name()
        global COUNTER
        COUNTER = itertools.count(1)
        try:
            if kind in ("def", "def*"):
                params = []
                if r.took("("):
                    while not r.took(")"):
                        if not r.took(","):
                            x = r.name()
                            params.append((x, int(r.next()) if r.took("/") else 0))
                r.local = {x: k for x, k in params if k}
                r.want(":=")
                f = r.formula()
                loose = free(f) - {x for x, _ in params}
                if loose:
                    raise Problem(f"free names {sorted(loose)}")
                world.definitions[name] = Definition(name, params, f, kind == "def*")
                if out is not None:
                    binders = " ".join(binder(x, k) for x, k in params)
                    out.append(wrap(f"abbrevFm {name} {binders}{' ' if binders else ''}:=\n  {Printer().formula(f)} ;"))
                continue
            formulas, sets = r.parameters()
            r.local = dict(formulas)
            premises = []
            if kind == "axiom":
                r.want(":")
            else:
                while not r.took("|-"):
                    h = r.name()
                    r.want(":")
                    premises.append((h, r.formula()))
                    r.took(";")
            goal = r.formula()
            loose = free(goal).union(*[free(h) for _, h in premises]) - set(sets)
            if loose:
                raise Problem(f"free names {sorted(loose)}")
            names = [x for x, _ in formulas] + sets + [h for h, _ in premises]
            if len(set(names)) < len(names):
                raise Problem("two parameters have the same name")
            lemma = Lemma(name, formulas, sets, premises, goal)
            if name in world.lemmas:
                raise Problem("the name is taken")
            if kind == "lemma" and out is not None and (only is None or name in only):
                start = time.time()
                p = Proof(r, world, seconds, log).steps(goal, dict(premises), False)
                if r.peek():
                    raise Problem(f"text after the proof: {r.peek()!r}")
                shown = Printer().term(p)
                log(f"  {name}: {time.time() - start:.1f} s, {len(shown)} characters")
                binders = [binder(x, k) for x, k in formulas] + [f"({x} : Set)" for x in sets]
                binders += [f"({h} : {Printer().formula(f)})" for h, f in premises]
                word = "Schema" if binders else "Thm"
                head = f"{word} {name} {' '.join(binders)}"
                out.append(wrap(f"{head}\n  : {Printer().formula(goal)}\n  := {shown} ;"))
            world.lemmas[name] = lemma
        except Problem as e:
            log(f"{os.path.basename(path)}: {name}: {e}")
            failed.append(name)
            if kind == "lemma" and "lemma" in locals() and lemma.name == name:
                world.lemmas.setdefault(name, lemma)
    if failed and out is not None:
        raise Problem(f"{len(failed)} failed: {' '.join(failed)}")


# [WHY] program/obt/zfct.obt declares its abbreviations as types, so the names used here are repeated. A mistake here
# cannot prove anything wrong: the type checker reads zfct.obt and refuses a proof that does not fit. No choice, no tarski.
ZFCT = """
def* Subset(a, b) := ∀x∈a. x ∈ b
def isEmpty(e) := ∀z. z ∉ e
def isPair(p, x, y) := ∀z. z ∈ p ↔ z = x ∨ z = y
def isOPair(p, x, y) := ∃s t. isPair_(s, x, x) ∧ isPair_(t, x, y) ∧ isPair_(p, s, t)
def OPairIn(x, y, g) := ∃p∈g. isOPair_(p, x, y)
def isSucc(s, x) := ∀z. z ∈ s ↔ z ∈ x ∨ z = x
def isInductive(w) := (∃e∈w. isEmpty_(e)) ∧ (∀x∈w. ∃s∈w. isSucc_(s, x))
def isOmega(w) := isInductive_(w) ∧ (∀v. isInductive_(v) → w ⊆ v)
def Injects(a, b) := ∃g. (∀x∈a. ∃y∈b. OPairIn(x, y, g)) ∧ (∀x y z. OPairIn(x, y, g) ∧ OPairIn(x, z, g) → y = z)
  ∧ (∀x y z. OPairIn(x, z, g) ∧ OPairIn(y, z, g) → x = y)
def isPower(p, x) := ∀y. y ∈ p ↔ y ⊆ x
def CH() := ∀w p. isOmega_(w) ∧ isPower_(p, w) → ∀s. s ⊆ p → Injects(s, w) ∨ Injects(p, s)
axiom extensionality : ∀a b. (∀x. x ∈ a ↔ x ∈ b) → a = b
axiom foundation : ∀a. (∃u. u ∈ a) → ∃u∈a. ¬ ∃x. x ∈ u ∧ x ∈ a
axiom pairing : ∀x y. ∃p. x ∈ p ∧ y ∈ p
axiom union : ∀a. ∃w. ∀y∈a. ∀x∈y. x ∈ w
axiom power_set : ∀a. ∃p. ∀x. x ⊆ a → x ∈ p
axiom infinity : ∃w. isInductive_(w)
axiom separation (P/1; a) : ∃b. ∀x. x ∈ b ↔ x ∈ a ∧ P(x)
axiom replacement (P/2; a) : (∀x∈a. ∃y. ∀z. P(x, z) ↔ z = y) → ∃b. ∀x∈a. ∃y∈b. P(x, y)
""".replace("_(", "(")


def binder(x, k):
    if not k:
        return f"({x} : Set)"
    return "(" + x + "".join(f"({v} : Set)" for v in Printer.POOL[:k]) + " : prop)"


def main():
    args, only = sys.argv[1:], None
    if args[:1] == ["--only"]:
        only, args = args[1].split(","), args[2:]
    for path in args:
        out = []
        try:
            read_file(path, World(), out, only)
        except Problem as e:
            sys.exit(f"{path}: {e}")
        if only is None:
            target = re.sub(r"\.steps$", ".obt", path)
            head = f"# Written by tools/set_proofs.py from {os.path.basename(path)}. Change that file, not this one.\n"
            with open(target, "w", encoding="utf-8") as f:
                f.write(head + "\n".join(out) + "\n")
            print(f"{target}: written")


if __name__ == "__main__":
    main()
