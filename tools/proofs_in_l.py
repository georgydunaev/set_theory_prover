#!/usr/bin/env python3
"""Carries proofs from V = L over into L (plan 17, steps 9 and 10; Lemma 2.1 of docs/explain/papers/zfct/ch_consistent.tex, carried out for these proofs).

    python3 tools/proofs_in_l.py

Reads the proofs of texts/continuum_hypothesis/X.steps for the files X of FILES and writes X_in_l.obt with the lemmas that GOALS need.
The lemma F_in_l is F with each quantifier restricted to L, for sets in L. Not trusted: tools/check_texts.py checks the files.

- A quantifier over L brings the hypothesis that its set is in L: l_x for the set x.
- An axiom becomes the lemma of axioms_in_l.steps with the same name. Separation in L needs a definable formula. So a lemma
  with a formula P gets the premise d_P that P is definable, if its proof needs it, and who cites the lemma proves it (Definability).
"""
import os
import sys

import set_proofs
from set_proofs import L, Definability, Lemma, Printer, Problem, World, derived_text, free, hypotheses, printed, read_file, read_parts, relativised

FOLDER = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "texts", "continuum_hypothesis")
FILES = ["sets", "operations", "levels", "constructible", "limit", "recursion", "order", "choice_from_l", "injections", "countable", "hull", "collapse",
         "continuum", "condensation"]
GOALS = ["choice_from_l", "continuum_from_l", "omega_is", "subset_level", "small_or_full"]
AXIOMS = {"extensionality": (), "foundation": (), "pairing": (), "union": (), "power_set": (), "infinity": (), "separation": ("P",),
          "replacement": ()}


def in_l(x):
    return ("p", L, (x,))


def lemmas_in(p, out):
    """Adds the names of the lemmas that the proof p cites."""
    stack = [p]
    while stack:
        p = stack.pop()
        if p[0] == "lemma":
            out.add(p[1].name)
        else:
            stack += [a for a in p[1:] if isinstance(a, tuple) and a and isinstance(a[0], str) and a[0] in KINDS]


KINDS = set_proofs.TERMS | {"all"}


def names_in(f, out):
    """Adds the names of the definitions and formula parameters in the formula f."""
    if f[0] == "p":
        out.add(f[1])
        for a in f[2]:
            if isinstance(a, tuple):
                names_in(a[2], out)
    else:
        for a in f[1:]:
            if isinstance(a, tuple):
                names_in(a, out)


class Carrier:
    def __init__(self, source, world):
        self.source, self.w, self.out = source, world, None
        self.needs = {name: set(formulas) for name, formulas in AXIOMS.items()}
        world.derive = self.definable
        world.definitions = {**source.definitions, **world.definitions}

    def write(self, text):
        kept, set_proofs.COUNTER = set_proofs.COUNTER, set_proofs.itertools.count(1)
        read_parts(text, FOLDER + "/in_l", self.w, self.out, None, 20, lambda s: None)
        set_proofs.COUNTER = kept

    def definable(self, name):
        self.write(derived_text("definable", name, self.w))

    def relative(self, f):
        """f restricted to L; writes the definitions X_in that are missing."""
        names = set()
        names_in(f, names)
        for x in sorted(names):
            if x in self.w.definitions and x + "_in" not in self.w.definitions:
                self.relative(self.w.definitions[x].body)
                self.write(derived_text("relative", x, self.w))
        return relativised(f, self.w, L)

    # ---- one lemma ----

    def lemma(self, lemma, proof):
        self.current, self.made = lemma, {}
        self.needs[lemma.name] = needed = set()
        self.arity = dict(lemma.formulas)
        table = {f"l_{x}": ("h", f"l_{x}") for x in lemma.sets}
        table.update({h: ("h", h) for h, _ in lemma.premises})
        p = self.proof(proof, table, frozenset(table) | {f"d_{x}" for x in self.arity})
        premises = [(f"d_{x}", self.is_definable(x)) for x, _ in lemma.formulas if x in needed]
        premises += [(f"l_{x}", in_l(x)) for x in lemma.sets] + [(h, self.relative(f)) for h, f in lemma.premises]
        done = Lemma(lemma.name + "_in_l", lemma.formulas, lemma.sets, premises, self.relative(lemma.goal))
        self.w.lemmas[done.name] = done
        self.out.append(printed(done, p))

    def is_definable(self, x):
        k = self.arity[x]
        return ("p", f"Definable{k}", (("lam", k, ("p", x, tuple(range(k - 1, -1, -1)))),))

    def obligation(self, k, f, table):
        """The proof that f, a formula over L with k variables, is definable."""
        formulas = set()
        names_in(f, formulas)
        formulas = [(x, n) for x, n in self.current.formulas if x in formulas]
        sets = sorted(free(f))
        if (k, f) not in self.made:
            context = {f"d_{x}": self.is_definable(x) for x, n in formulas if n}
            context.update({f"l_{x}": in_l(x) for x in sets})
            q = Definability(self.w, context, self.write).prove(k, f)
            used = {}
            hypotheses(q, used)
            if q[0] != "h":
                lemma = Lemma(f"{self.current.name}_formula{len(self.made) + 1}", formulas, sets, [(h, g) for h, g in context.items() if h in used],
                              ("p", f"Definable{k}", (("lam", k, f),)))
                self.w.lemmas[lemma.name] = lemma
                self.out.append(printed(lemma, q))
                q = ("lemma", lemma, tuple(("lam", n, ("p", x, tuple(range(n - 1, -1, -1)))) for x, n in formulas))
                for x in sets:
                    q = ("at", q, x)
                for h, _ in lemma.premises:
                    q = ("mp", q, ("h", h))
            self.made[k, f] = q, {x for x, _ in formulas if f"d_{x}" in used}
        q, used = self.made[k, f]
        self.needs[self.current.name] |= used

        def place(q):
            if q[0] == "h":
                return table.get(q[1], q)
            return (q[0], place(q[1]), place(q[2])) if q[0] == "mp" else ("at", place(q[1]), q[2]) if q[0] == "at" else q
        return place(q)

    # ---- one proof ----

    def member(self, x, table):
        if f"l_{x}" not in table:
            raise Problem(f"nothing says that {x} is in L")
        return table[f"l_{x}"]

    def proof(self, p, table, scope):
        o = p[0]

        def go(q, table=table, scope=scope):
            return self.proof(q, table, scope)

        def bind(h):
            while h in scope:
                h += "'"
            return h
        if o == "h":
            return table[p[1]]
        if o in ("mp", "at", "lemma"):
            args, head = [], p
            while head[0] in ("mp", "at"):
                args.append(head[2])
                head = head[1]
            args.reverse()
            if head[0] == "lemma":
                lemma, given = head[1], head[2]
                n, m = len(lemma.sets), len(lemma.sets) + len(lemma.premises)
                if len(args) < m:
                    return go(Printer().expanded(head, args))
                given = tuple(("lam", a[1], self.relative(a[2])) for a in given)
                q = ("lemma", self.w.lemmas[lemma.name + "_in_l"], given)
                for x in args[:n]:
                    q = ("at", q, x)
                for (x, k), a in zip(lemma.formulas, given):
                    if x in self.needs[lemma.name]:
                        q = ("mp", q, self.obligation(k, a[2], table))
                for x in args[:n]:
                    q = ("mp", q, self.member(x, table))
                for a in args[n:m]:
                    q = ("mp", q, go(a))
                args = args[m:]
            else:
                q = go(head)
            for a in args:
                q = ("mp", ("at", q, a), self.member(a, table)) if isinstance(a, str) else ("mp", q, go(a))
            return q
        if o in ("left", "right"):
            return (o, go(p[1]))
        if o == "both":
            return (o, go(p[1]), go(p[2]))
        if o in ("inl", "inr", "classical"):
            return (o, self.relative(p[1]), go(p[2]))
        if o == "some":
            return (o, ("and", in_l(0), self.relative(p[1])), p[2], ("both", self.member(p[2], table), go(p[3])))
        if o == "refl":
            return p
        if o == "replace":
            return (o, self.relative(p[1]), go(p[2]), go(p[3]))
        if o == "assume":
            h = bind(p[2])
            return (o, self.relative(p[1]), h, go(p[3], {**table, p[2]: ("h", h)}, scope | {h}))
        if o == "all":
            h = bind(f"l_{p[1]}")
            return (o, p[1], ("assume", in_l(p[1]), h, go(p[2], {**table, f"l_{p[1]}": ("h", h)}, scope | {h})))
        if o == "open":
            h = bind(p[3])
            return (o, go(p[1]), p[2], h, go(p[4], {**table, p[3]: ("right", ("h", h)), f"l_{p[2]}": ("left", ("h", h))}, scope | {h}))
        if o == "cases":
            h, k = bind(p[2]), bind(p[4])
            return (o, go(p[1]), h, go(p[3], {**table, p[2]: ("h", h)}, scope | {h}), k, go(p[5], {**table, p[4]: ("h", k)}, scope | {k}))
        raise Problem(o)


def main():
    set_proofs.with_fixed_order()
    sys.setrecursionlimit(20000)
    quiet = lambda s: None
    source, begins = World(), {}
    for name in FILES:
        read_file(f"{FOLDER}/{name}.steps", source, [], log=quiet)
        begins[name] = len(source.proofs)
    needed, stack = set(), list(GOALS)
    while stack:
        name = stack.pop()
        if name not in needed and name in source.proofs:
            needed.add(name)
            cited = set()
            lemmas_in(source.proofs[name][1], cited)
            stack += cited
    world = World()
    read_file(f"{FOLDER}/relative.steps", world, [], log=quiet)
    read_file(f"{FOLDER}/axioms_in_l.steps", world, None, log=quiet)
    carrier = Carrier(source, world)
    proofs, at, before, failed = list(source.proofs.values()), 0, "axioms_in_l", 0
    for name in FILES:
        carrier.out = []
        for lemma, proof in proofs[at:begins[name]]:
            if lemma.name in needed:
                try:
                    carrier.lemma(lemma, proof)
                except Problem as e:
                    print(f"{name}: {lemma.name}: {e}")
                    failed += 1
        at = begins[name]
        if not carrier.out:
            continue
        with open(f"{FOLDER}/{name}_in_l.obt", "w", encoding="utf-8") as f:
            f.write(f"# Written by tools/proofs_in_l.py from {name}.steps. Change that file, not this one.\n"
                    f"# The lemmas of {name}.obt with their quantifiers restricted to L.\nuse \"{before}.obt\";\n" + "\n".join(carrier.out) + "\n")
        before = f"{name}_in_l"
        print(f"{name}_in_l.obt: {len(carrier.out)} entries")
    if failed:
        sys.exit(f"{failed} failed")


if __name__ == "__main__":
    main()
