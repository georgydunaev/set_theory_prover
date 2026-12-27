#!/usr/bin/env python3
"""A type theory from a category: a presentation (.cat), or a category with proved laws (.obt), in; a theory file (.obt) out.

  python3 tools/theory_factory.py INPUT.cat [-o OUT.obt] [--check]
  python3 tools/theory_factory.py INPUT.obt [-o OUT.obt]      tools/proved_category.py; always checked
  python3 tools/theory_factory.py --simplexes N [-o OUT.cat]

Without -o the output stands beside the input: NAME.obt for NAME.cat, NAME_theory.obt for NAME.obt. --check writes the file only if the type checker accepts it.
What goes in, what comes out and what is guaranteed: docs/explain/THEORY_FACTORY.md. In short:

  read_category   the text, or a refusal
  complete        the equations as rewriting rules on paths (Knuth-Bendix)
  Paths           finite or not, the arrows, the terminal objects, the inverses
  TermRules       the computation rules on terms, with a constructor for a terminal object
  write_theory    the .obt text
  Model           the check in the presheaf model; it uses nothing of complete, Paths and TermRules

A path is a tuple of arrow names, the last applied one first: `r s` is ("r", "s") and means r after s.
"""
import argparse
import itertools
import os
import re
import subprocess
import sys
import textwrap
from collections import deque

import proved_category

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STD = os.path.join(REPO, "program", "obt", "std")
USED = ("functions.obt", "pairs.obt", "list.obt")  # list.obt uses bool, identity and nat
MAX_RULES = 200        # of the completion
MAX_LENGTH = 40        # of a left side in the completion
MAX_EQUATIONS = 20000  # looked at by the completion
MAX_ARROWS = 200       # the check of associativity looks at triples of arrows
MAX_NODES = 50000      # of one enumeration in the model
NAME = re.compile(r"[A-Za-z][A-Za-z0-9_']*$")
BLOCKS = ("Type", "Const", "Axm", "Schema", "Thm", "abbrevType", "abbrevFm", "abbrevTerm", "abbrevPrf")
SECTIONS = ("Formation", "Introduction", "Elimination", "Computation", "Uniqueness", "End")
KEYWORDS = {*BLOCKS, *SECTIONS, "use", "and", "type", "W", "M", "id"}


class Refused(Exception):
    """The input is refused; the message is for its author."""


class FactoryError(Exception):
    """The factory contradicts itself: a mistake in this file, not in the input."""


# ==== reading ====

class Category:
    """A presentation. equations and theorems: (name, left, right, source, target)."""

    def __init__(self):
        self.objects, self.arrows, self.equations, self.theorems = [], {}, [], []
        self.name = None

    def end(self, path, source):
        return self.arrows[path[0]][1] if path else source

    def rank(self, path):
        """The key of the order on paths: length, then the order in which the arrows are declared."""
        return (len(path), [self.number[g] for g in path])

    def number_arrows(self):
        self.number = {g: i for i, g in enumerate(self.arrows)}


def tokens(text):
    text = re.sub(r"#[^\n]*", "", text)
    return re.findall(r':=|->|=>|=COMP=|\|-|[():;.*|]|"(?:[^"\\\n]|\\["\\n])*"|[A-Za-z0-9_\']+', text)


def declared_names(text):
    """The names that a theory file declares: the names of its blocks and the symbols of its rules."""
    found, statement = set(), []
    for word in tokens(re.sub(r"(?m)^use .*$", "", text)):
        if statement and statement[-1] in BLOCKS + ("and",):
            found.add(word)
        if word != ";":
            statement.append(word)
            continue
        cut = statement.index("|-") if "|-" in statement else -1
        premises, conclusion = statement[:max(cut, 0)], statement[cut + 1:]
        while conclusion and conclusion[0] in SECTIONS:
            conclusion = conclusion[1:]
        head = next((w for w in conclusion if w != "("), None)
        variables = {name for mark, name, after in zip(premises, premises[1:], premises[2:]) if mark == "(" and after in (":", "(")}
        if head and head not in variables and not set(statement) & set(BLOCKS):
            found.add(head)
        statement = []
    return {n for n in found if re.match(r"[A-Za-z0-9_']+$", n)} - KEYWORDS


def reserved_names():
    names = set()
    for file in sorted(os.listdir(STD)):
        if file.endswith(".obt"):
            with open(os.path.join(STD, file), encoding="utf-8") as f:
                names |= declared_names(f.read())
    return names


def read_category(text):
    category, taken, reserved = Category(), set(), reserved_names()

    def new(name, kind, line):
        if not NAME.match(name):
            raise Refused(f"line {line}: {name!r} is no name: a letter, then letters, digits, _ and '")
        if name in KEYWORDS:
            raise Refused(f"line {line}: {name} has a fixed meaning and cannot name {kind}")
        if name in reserved:
            raise Refused(f"line {line}: {name} is a name of the library program/obt/std and cannot name {kind}")
        if name in taken:
            raise Refused(f"line {line}: the name {name} is declared twice")
        taken.add(name)

    def path(words, line):
        if words == ["id"]:
            return ()
        if not words:
            raise Refused(f"line {line}: expected PATH = PATH, where a path is a list of arrows, or id")
        for g in words:
            if g == "id":
                raise Refused(f"line {line}: id stands alone on its side of an equation")
            if g not in category.arrows:
                raise Refused(f"line {line}: unknown arrow {g}")
        for g, f in zip(words, words[1:]):
            if category.arrows[f][1] != category.arrows[g][0]:
                raise Refused(f"line {line}: {g} {f} does not compose: {f} ends in {category.arrows[f][1]}, {g} begins in {category.arrows[g][0]}")
        return tuple(words)

    def equation(words, name, line):
        if words.count("=") != 1:
            raise Refused(f"line {line}: expected PATH = PATH, where a path is a list of arrows, or id")
        cut = words.index("=")
        left, right = path(words[:cut], line), path(words[cut + 1:], line)
        if not left and not right:
            raise Refused(f"line {line}: id = id does not say at which object")
        one = left or right
        source, target = category.arrows[one[-1]][0], category.arrows[one[0]][1]
        for side in (left, right):
            ends = (category.arrows[side[-1]][0], category.arrows[side[0]][1]) if side else (source, source)
            if ends != (source, target):
                raise Refused(f"line {line}: the sides have different ends: {source} -> {target} and {ends[0]} -> {ends[1]}")
        return name, left, right, source, target

    for line, content in enumerate(text.split("\n"), 1):
        words = re.findall(r"->|[:=]|[^\s:=]+", content.split("#", 1)[0])
        if not words:
            continue
        kind, rest = words[0], words[1:]
        if kind == "category" and len(rest) == 1 and category.name is None:
            if not NAME.match(rest[0]):
                raise Refused(f"line {line}: {rest[0]!r} is no name: a letter, then letters, digits, _ and '")
            category.name = rest[0]
        elif kind == "objects":
            for name in rest:
                new(name, "an object", line)
                category.objects.append(name)
        elif kind == "arrow" and len(rest) == 5 and rest[1] == ":" and rest[3] == "->":
            for name in (rest[2], rest[4]):
                if name not in category.objects:
                    raise Refused(f"line {line}: unknown object {name}")
            new(rest[0], "an arrow", line)
            category.arrows[rest[0]] = (rest[2], rest[4])
        elif kind == "equation":
            category.equations.append(equation(rest, f"equation_{len(category.equations) + 1}", line))
        elif kind == "theorem" and len(rest) > 2 and rest[1] == ":":
            new(rest[0], "a theorem", line)
            category.theorems.append(equation(rest[2:], rest[0], line))
        else:
            raise Refused(f"line {line}: expected category NAME, objects NAME ..., arrow NAME : OBJECT -> OBJECT, "
                          "equation PATH = PATH or theorem NAME : PATH = PATH")
    if category.name is None:
        raise Refused("the line category NAME is missing")
    if not category.objects:
        raise Refused("a category without objects: in its presheaves every type has exactly one element, also Empty")
    made = [f"equation_{i + 1}" for i in range(len(category.equations))]
    made += [obj + end for obj in category.objects for end in ("_point", "_rec", "_only", "_equal", "_constant")]
    for name in made:
        if name in taken:
            raise Refused(f"the factory needs the name {name} for itself")
    category.number_arrows()
    return category


def simplexes(top):
    """The simplex category up to dimension `top`, with all simplicial identities (in the order of maps, not of presheaves)."""
    lines = [f"# Written by tools/theory_factory.py --simplexes {top}",
             "# Dn is the simplex of dimension n. dn_i : D(n-1) -> Dn leaves out corner i; sn_j : D(n+1) -> Dn takes corner j twice.",
             f"category Simplexes{top}", "objects " + " ".join(f"D{n}" for n in range(top + 1))]
    lines += [f"arrow d{n}_{i} : D{n - 1} -> D{n}" for n in range(1, top + 1) for i in range(n + 1)]
    lines += [f"arrow s{n}_{j} : D{n + 1} -> D{n}" for n in range(top) for j in range(n + 1)]
    for n in range(2, top + 1):
        lines += [f"equation d{n}_{j} d{n - 1}_{i} = d{n}_{i} d{n - 1}_{j - 1}" for j in range(n + 1) for i in range(j)]
    for n in range(top - 1):
        lines += [f"equation s{n}_{j} s{n + 1}_{i} = s{n}_{i} s{n + 1}_{j + 1}" for j in range(n + 1) for i in range(j + 1)]
    for n in range(top):
        for j, i in itertools.product(range(n + 1), range(n + 2)):
            if i in (j, j + 1):
                right = "id"
            else:
                right = f"d{n}_{i} s{n - 1}_{j - 1}" if i < j else f"d{n}_{i - 1} s{n - 1}_{j}"
            lines.append(f"equation s{n}_{j} d{n + 1}_{i} = {right}")
    return "\n".join(lines) + "\n"


# ==== rewriting of paths ====

def find(path, part):
    """The first place of `part` in `path`, or None."""
    for i in range(len(path) - len(part) + 1):
        if path[i:i + len(part)] == part:
            return i
    return None


def normal(path, rules):
    changed = True
    while changed:
        changed = False
        for left, right in rules.items():
            i = find(path, left)
            if i is not None:
                path, changed = path[:i] + right + path[i + len(left):], True
    return path


def complete(category):
    """Knuth-Bendix completion: confluent rules, left side -> right side, that give the equations of the category."""
    def refuse(limit):
        raise Refused(f"the equations do not become confluent rules within the limit ({limit}); "
                      "another order of the arrows in the input may help")
    pending = [(left, right) for _, left, right, _, _ in category.equations]
    rules, looked = {}, 0
    while pending:
        looked += 1
        if looked > MAX_EQUATIONS:
            refuse(f"{MAX_EQUATIONS} equations")
        pending.sort(key=lambda e: len(e[0]) + len(e[1]), reverse=True)
        left, right = (normal(side, rules) for side in pending.pop())
        if left == right:
            continue
        if category.rank(left) < category.rank(right):
            left, right = right, left
        if len(left) > MAX_LENGTH:
            refuse(f"a left side of {MAX_LENGTH} arrows")
        for old in [l for l in rules if find(l, left) is not None]:
            pending.append((old, rules.pop(old)))
        rules[left] = right
        rules = {l: normal(r, rules) for l, r in rules.items()}
        if len(rules) > MAX_RULES:
            refuse(f"{MAX_RULES} rules")
        for other in list(rules):
            for (a, b) in {(left, other), (other, left)}:
                for k in range(1, min(len(a), len(b))):
                    if a[-k:] == b[:k]:
                        pending.append((rules[a] + b[k:], a[:-k] + rules[b]))
    return dict(sorted(rules.items(), key=lambda rule: category.rank(rule[0])))


class Paths:
    """What the confluent rules on paths decide. The arrows of the category are the paths that no rule fits (normal forms)."""

    def __init__(self, category, rules):
        self.category, self.rules = category, rules
        self.count = self.number_of_arrows()
        self.finite = self.count is not None
        if self.finite and self.count > MAX_ARROWS:
            raise Refused(f"the category is finite, but has {self.count} arrows: the check in the model is made for at most {MAX_ARROWS}")
        self.homs = self.normal_forms() if self.finite else None
        self.terminals = [t for t in category.objects if all(len(self.homs[a, t]) == 1 for a in category.objects)] if self.finite else []

    def normal(self, path):
        return normal(path, self.rules)

    def number_of_arrows(self):
        """The number of normal forms, None if there are infinitely many. [WHY] The paths that no rule fits are the walks of a
        finite automaton: a state is an object and the longest end of the walk that begins a left side. There are infinitely
        many walks exactly if the automaton has a cycle."""
        lefts = {left[::-1] for left in self.rules}  # from the first applied arrow on
        begins = {left[:k] for left in lefts for k in range(len(left))} | {()}

        def step(state, g):
            walk = state[1] + (g,)
            ends = [walk[k:] for k in range(len(walk) + 1)]
            if any(end in lefts for end in ends):
                return None
            return self.category.arrows[g][1], next(end for end in ends if end in begins)
        starts = [(obj, ()) for obj in self.category.objects]
        edges, queue = {}, deque(starts)
        while queue:
            state = queue.popleft()
            if state not in edges:
                edges[state] = [after for g, (source, _) in self.category.arrows.items() if source == state[0]
                                for after in [step(state, g)] if after is not None]
                queue.extend(edges[state])
        entering = {state: 0 for state in edges}
        for after in itertools.chain(*edges.values()):
            entering[after] += 1
        walks = {state: int(state in starts) for state in edges}
        free, done, total = [s for s in edges if not entering[s]], 0, 0
        while free:
            state = free.pop()
            done, total = done + 1, total + walks[state]
            for after in edges[state]:
                walks[after] += walks[state]
                entering[after] -= 1
                if not entering[after]:
                    free.append(after)
        return total if done == len(edges) else None

    def normal_forms(self):
        homs = {pair: [] for pair in itertools.product(self.category.objects, repeat=2)}
        layer = [(obj, obj, ()) for obj in self.category.objects]
        while layer:
            for source, target, path in layer:
                homs[source, target].append(path)
            layer = [(source, end, (g,) + path) for source, target, path in layer for g, (begin, end) in self.category.arrows.items()
                     if begin == target and self.normal((g,) + path) == (g,) + path]
        return homs

    def inverse(self, g):
        """An inverse of the arrow g; None if there is none, or, in an infinite category, if none was found."""
        source, target = self.category.arrows[g]
        if self.finite:
            candidates = self.homs[target, source]
        else:
            candidates = [p for k in range(3) for p in itertools.product(self.category.arrows, repeat=k)]
            candidates = [p for p in candidates if self.composable(p, target, source)]
        return next((p for p in candidates if self.normal((g,) + p) == () == self.normal(p + (g,))), None)

    def composable(self, path, source, target):
        for g in reversed(path):
            begin, end = self.category.arrows[g]
            if begin != source:
                return False
            source = end
        return source == target

    def excluded_middle(self):
        """(True, False or None for not decided; the reason). Every arrow has an inverse if every arrow of the input has one."""
        without = [g for g in self.category.arrows if self.inverse(g) is None]
        if not without:
            return True, "every arrow has an inverse"
        if self.finite:
            return False, f"{without[0]} has no inverse"
        if () not in self.rules.values():  # no path but the empty one is then equal to an identity
            return False, f"{without[0]} has no inverse, because no rule gives an identity"
        return None, f"no inverse of {without[0]} was found, and the category is not finite"


# ==== rules on terms ====

class TermRules:
    """The computation rules on terms. A term is (path, end): the path applied to `end`, which is ("var", OBJECT), a variable, or
    ("const", NAME), a closed element.

    Without a terminal object they are the rules on paths. A terminal object T gets one constructor, T_point, and every arrow
    into T computes to it. Call an arrow a -> c constant if it goes through T; then its value is a closed element of c, one for
    each arrow T -> c. For x in an object that is not terminal:
      arrows into T:   (e x) = T_point
      constant paths:  (u x) = the closed term chosen for its value
      other paths:     the rules on paths, (l x) = (r x)
      closed terms:    t = the closed term chosen for the same element
    The chosen term is the least one: the shortest, then by the order of the arrows. If a rule for a constant path would
    fit inside it, that element gets a name of its own, a constant T -> c; so chosen terms never compute.
    An equation between arrows from T is not a rule for a variable of T: r (s x) = x and r e = T_point disagree. It holds for
    T_point by the rules, and for a variable by the induction rule of T.

    [WHY] It ends: a rule on paths makes a term smaller; a rule with a closed right side makes a term with a variable
    closed, once; and a closed term gets smaller, because the chosen term is the least of its value. Together with
    `check` (all critical pairs) the rules are confluent."""

    def __init__(self, category, paths):
        self.category, self.paths = category, paths
        self.points = {t: t + "_point" for t in paths.terminals}
        self.named = {}       # name -> (object, a path from the first terminal object: the element that the name stands for)
        self.dropped = None   # why a terminal object got no constructor
        if self.points and not self.epi():
            self.points = {}
        if self.points:
            self.rules = self.with_points()
        else:
            self.rules = [((left, ("var", self.source(left))), (right, ("var", self.source(left)))) for left, right in paths.rules.items()]
        self.check()

    def source(self, path):
        return self.category.arrows[path[-1]][0]

    def epi(self):
        """Is an arrow from T determined by its composite with a -> T, for each a? [WHY] If p e = q e for two arrows p, q from T,
        then (e x) = T_point would leave of this equation: if a has an element, (p T_point) = (q T_point). No rule says that."""
        homs, first = self.paths.homs, self.paths.terminals[0]
        for a, c in itertools.product(self.category.objects, repeat=2):
            seen = {}
            for p in homs[first, c]:
                q = seen.setdefault(self.paths.normal(p + homs[a, first][0]), p)
                if q != p:
                    self.dropped = (f"two different arrows from it, {' '.join(q)} and {' '.join(p)}, "
                                    f"become equal after {' '.join(homs[a, first][0])}")
                    return False
        return True

    def key(self, term):
        """The order of closed terms."""
        return self.category.rank(term[0]) + (self.seeds.index(term[1][1]),)

    def with_points(self):
        arrows, homs, norm = self.category.arrows, self.paths.homs, self.paths.normal
        first, points = self.paths.terminals[0], self.points
        others = [a for a in self.category.objects if a not in points]
        value = {}  # (source, normal path) of a constant arrow -> its value, a normal path from `first`
        for a, c in itertools.product(others, self.category.objects):
            for p in homs[first, c]:
                value[a, norm(p + homs[a, first][0])] = p

        def constant(path):
            """Where the outer end of a constant path from an object that is not terminal stands, the innermost such place; or None."""
            for i in reversed(range(len(path))):
                for j in range(i + 1, len(path) + 1):
                    if self.source(path[i:j]) in others and (self.source(path[i:j]), norm(path[i:j])) in value:
                        return i
            return None
        elements = {points[t]: (t, homs[first, t][0]) for t in points}
        while True:
            self.seeds = list(elements)
            chosen = self.least_terms(elements)
            bad = next(((c, p, term) for (c, p), term in chosen.items() if constant(term[0]) is not None), None)
            if bad is None:
                break
            inner = bad[2][0][constant(bad[2][0]):]
            obj = arrows[inner[0]][1]
            name = next(n for n in (f"{obj}_point_{k}" for k in itertools.count(1)) if n not in elements)
            if name in arrows or name in self.category.objects or name in {t[0] for t in self.category.theorems}:
                raise Refused(f"the factory needs the name {name} for itself")
            elements[name] = self.named[name] = (obj, norm(inner + elements[bad[2][1][1]][1]))

        rules = [(((e,), ("var", a)), ((), ("const", points[t]))) for e, (a, t) in arrows.items() if t in points]
        rules += [((left, ("var", self.source(left))), (right, ("var", self.source(left)))) for left, right in self.paths.rules.items()
                  if self.source(left) in others and (self.source(left), norm(left)) not in value]
        for a, c in itertools.product(others, self.category.objects):
            for v in homs[a, c]:
                if (a, v) not in value:
                    rules += [(((g,) + v, ("var", a)), chosen[end, value[a, norm((g,) + v)]]) for g, (begin, end) in arrows.items()
                              if begin == c and end not in points and (a, norm((g,) + v)) in value]
        for (c, p), (path, seed) in chosen.items():
            for g, (begin, end) in arrows.items():
                if begin == c and end not in points and chosen[end, norm((g,) + p)] != ((g,) + path, seed):
                    rules.append((((g,) + path, seed), chosen[end, norm((g,) + p)]))
        # a rule whose left side computes by the other rules is not needed
        for rule in sorted(rules, key=lambda rule: len(rule[0][0]), reverse=True):
            rest = [r for r in rules if r is not rule]
            if self.step(rule[0], rest) is not None:
                rules = rest
        return rules

    def least_terms(self, elements):
        """For each element (object, path from the first terminal object) its least closed term."""
        chosen = {}
        layer = [(element, ((), ("const", name))) for name, element in elements.items()]
        while layer:
            for element, term in sorted(layer, key=lambda pair: self.key(pair[1])):
                chosen.setdefault(element, term)
            layer = [((end, self.paths.normal((g,) + p)), ((g,) + path, seed)) for (c, p), (path, seed) in
                     [(e, t) for e, t in chosen.items() if len(t[0]) == len(layer[0][1][0])]
                     for g, (begin, end) in self.category.arrows.items() if begin == c]
            layer = [(element, term) for element, term in layer if element not in chosen]
        return chosen

    @staticmethod
    def step(term, rules):
        """One step of computing, or None."""
        path, end = term
        for (left, left_end), (right, right_end) in rules:
            if left_end[0] == "const":
                if end == left_end and path[len(path) - len(left):] == left and len(path) >= len(left):
                    return path[:len(path) - len(left)] + right, right_end
                continue
            i = find(path, left)
            if i is not None:
                if right_end[0] == "const":
                    return path[:i] + right, right_end
                return path[:i] + right + path[i + len(left):], end
        return None

    def compute(self, term):
        while term is not None:
            last, term = term, self.step(term, self.rules)
        return last

    def check(self):
        """Every rule goes down in the order, and every critical pair has a common form."""
        for (left, end), (right, right_end) in self.rules:
            if end == right_end or end[0] == "const":
                down = (self.key((left, end)) > self.key((right, right_end)) if end[0] == "const"
                        else self.category.rank(left) > self.category.rank(right))
            else:
                down = self.compute((right, right_end)) == (right, right_end)
            if not down:
                raise FactoryError(f"the rule for {left} {end} does not go down")
        for one, two in itertools.product(self.rules, repeat=2):
            (left, end), (inner, inner_end) = one[0], two[0]
            peaks = []
            if end[0] == "var":  # the left side of `two` begins inside that of `one` and goes on in its variable
                peaks += [(left[:-k] + inner, inner_end) for k in range(1, min(len(left), len(inner)) + 1) if left[-k:] == inner[:k]]
            if inner_end[0] == "var" or end == inner_end:  # the left side of `two` stands inside that of `one`
                peaks += [(left, end)] if find(left, inner) is not None else []
            for peak in peaks:
                results = {self.compute(after) for after in self.all_steps(peak)}
                if len(results) > 1:
                    raise FactoryError(f"the rules are not confluent at {peak}: {results}")

    def all_steps(self, term):
        path, end = term
        for i in range(len(path)):
            for j in range(i + 1, len(path) + 1):
                for left, right in self.rules:
                    if path[i:j] == left[0] and (left[1][0] == "var" or (j == len(path) and end == left[1])):
                        yield (path[:i] + right[0], right[1]) if right[1][0] == "const" else (path[:i] + right[0] + path[j:], end)


# ==== writing ====

def variables(category):
    """Names for the variables of the theory file that are no names of the category."""
    taken = {*category.objects, *category.arrows, *(t[0] for t in category.theorems)}
    return {name: next(n for n in (name + "'" * k for k in itertools.count()) if n not in taken) for name in "xyphPA"}


def terminal_block(obj, names):
    """The rules of a type with one element."""
    x, p, P = names["x"], names["p"], names["P"]
    point, rec = obj + "_point", obj + "_rec"
    motive = f"({P}({x} : {obj}) : type) ({p} : ({P} {point}))"
    return proved_category.type_block(obj, formation=f"{obj} : type ;", introduction=f"{point} : {obj} ;",
        elimination=f"{motive} ({x} : {obj}) |- ({rec} {P} {p} {x}) : ({P} {x}) ;",
        computation=f"{motive} |- ({rec} {P} {p} {point}) =COMP= {p} : ({P} {point}) ;",
        uniqueness=proved_category.NoRule(f"that every element is equal to {point} is the theorem {obj}_only, below. The system does not compute with it."))


def terminal_theorems(obj, names):
    x, y, h, A = (names[n] for n in "xyhA")
    return f"""Schema {obj}_only ({x} : {obj}) : (Id {obj} {x} {obj}_point) :=
  ({obj}_rec ({y}. (Id {obj} {y} {obj}_point)) (refl {obj}_point) {x}) ;
Schema {obj}_equal ({x} : {obj}) ({y} : {obj}) : (Id {obj} {x} {y}) :=
  (trans {obj} {x} {obj}_point {y} ({obj}_only {x}) (sym {obj} {y} {obj}_point ({obj}_only {y}))) ;
# a function on {obj} is constant
Schema {obj}_constant ({A} : type) ({h}({x} : {obj}) : {A}) ({x} : {obj}) : (Id {A} ({h} {x}) ({h} {obj}_point)) :=
  (map_eq {obj} {A} ({y}. ({h} {y})) {x} {obj}_point ({obj}_only {x})) ;
"""


def shown(path):
    return " ".join(path) or "id"


def count(n, noun):
    return f"{n} {noun}" + ("" if n == 1 else "s")


def comment(text):
    return "".join(f"# {line}\n" for line in textwrap.wrap(text, 116, subsequent_indent="  "))


def write_theory(category, paths, terms, checked, source, directory):
    """The text of the theory file; `checked`: what the model check answers, None if it was not made."""
    names = variables(category)
    x, y = names["x"], names["y"]

    def term(t, variable=x):
        path, (kind, name) = t
        text = variable if kind == "var" else name
        for g in reversed(path):
            text = f"({g} {text})"
        return text

    def target(t):
        path, (kind, name) = t
        begin = name if kind == "var" else next((o for o, p in terms.points.items() if p == name), None) or terms.named[name][0]
        return category.end(path, begin)
    out = [comment(f"The type theory of the presheaves on the category {category.name}. "
                   f"Written by tools/theory_factory.py from {source}; do not edit."), "#\n"]
    middle, reason = paths.excluded_middle()
    facts = [f"The category is finite: {count(paths.count, 'arrow')}, with the identities." if paths.finite else "The category is not finite.",
             {True: "Excluded middle holds in these presheaves", False: "Excluded middle does not hold in these presheaves",
              None: "Whether excluded middle holds in these presheaves was not decided"}[middle] + f": {reason}."]
    if not paths.finite:
        facts.append("A terminal object was not looked for: that is done for finite categories.")
    elif not paths.terminals:
        facts.append("There is no terminal object, so no type below gets a closed element.")
    elif terms.dropped:
        facts.append(f"The terminal object {paths.terminals[0]} gets no constructor: {terms.dropped}.")
    else:
        facts += [f"The object {t} is terminal: the type {t} has one element, {t}_point, and an induction rule." for t in terms.points]
    facts += [f"{name} is the closed element that belongs to the arrow {shown(path)}." for name, (_, path) in terms.named.items()]
    out.append("# Known:\n" + "".join(comment("- " + fact) for fact in facts))
    checks = [f"every critical pair of the computation rules ({count(len(terms.rules), 'rule')}) has a common form; that computing ends "
              "is argued on paper, in tools/theory_factory.py;"]
    checks += checked or ["not checked: the rules in the presheaf model, because the category is not finite."]
    out.append("# Checked by the run that wrote this file:\n" + "".join(comment("- " + check) for check in checks))
    out.append(comment("The theory is sound for these presheaves, not complete: more holds in them than follows from the rules. "
                       "A type without an induction rule may have elements that no arrow below makes. See docs/explain/THEORY_FACTORY.md.") + "\n")
    out += [f'use "{os.path.relpath(os.path.join(STD, name), directory)}";\n' for name in USED]
    out.append("\n# ==== objects ====\n\n")
    out += [terminal_block(obj, names) if obj in terms.points else proved_category.object_block(obj) for obj in category.objects]
    if category.arrows:
        out.append("\n# ==== arrows ====\n\n")
        typings = [f"{g} ({x} : {a}) |- ({g} {x}) : {b} ;" for g, (a, b) in category.arrows.items()]
        typings += [f"{name} {name} : {obj} ;" for name, (obj, _) in terms.named.items()]
        out.append("Const " + "\n  and ".join(typings) + "\n")
        if terms.rules:
            out.append("  Computation\n")
        for left, right in terms.rules:
            premise = f"({x} : {left[1][1]}) |- " if left[1][0] == "var" else ""
            out.append(f"    {premise}{term(left)} =COMP= {term(right)} : {target(left)} ;\n")
        out.append("End ;\n")
    if terms.points:
        out.append("\n# ==== a type with one element ====\n\n")
        out += [terminal_theorems(obj, names) for obj in terms.points]
    for title, equations in (("the equations of the input", category.equations), ("theorems of the input", category.theorems)):
        if equations:
            out.append(f"\n# ==== {title} ====\n\n")
        for name, left, right, a, c in equations:
            if paths.normal(left) != paths.normal(right):
                raise Refused(f"the theorem {name} does not follow from the equations: {shown(left)} is {shown(paths.normal(left))}, "
                              f"{shown(right)} is {shown(paths.normal(right))}")
            sides = [(side, ("var", a)) for side in (left, right)]
            if terms.compute(sides[0]) == terms.compute(sides[1]):
                proof, how = f"(refl {term(sides[0])})", "by computing"
            elif a in terms.points:
                point = ("const", terms.points[a])
                if terms.compute((left, point)) != terms.compute((right, point)):
                    raise FactoryError(f"{name} does not hold at {point[1]}")
                proof = f"({a}_rec ({y}. (Id {c} {term(sides[0], y)} {term(sides[1], y)})) (refl {term((left, point))}) {x})"
                how = f"by induction on {a}"
            else:
                raise FactoryError(f"{name} is lost")
            out.append(f"# {shown(left)} = {shown(right)}, {how}\nSchema {name} ({x} : {a}) : (Id {c} {term(sides[0])} {term(sides[1])}) :=\n  {proof} ;\n")
    return "".join(out)


# ==== the check in the presheaf model ====

class ModelError(Exception):
    """The theory file is not true in the presheaves on the category."""


class Arrows:
    """All arrows from one object, from the equations of the input alone: the method of Todd and Coxeter. Begin with the identity,
    apply every arrow, and identify what an equation makes equal, with all consequences. No order and no rewriting rules."""

    def __init__(self, category, source):
        self.category, self.objects, self.words, self.same, self.next = category, [source], [()], [0], [{}]
        node = 0
        while node < len(self.objects):
            if self.find(node) == node:
                for _, left, right, begin, _ in category.equations:
                    if begin == self.objects[node]:
                        self.identify(self.trace(node, left), self.trace(node, right))
                for g, (begin, _) in category.arrows.items():
                    if begin == self.objects[node]:
                        self.apply(node, g)
            node += 1

    def find(self, node):
        while self.same[node] != node:
            node = self.same[node]
        return node

    def apply(self, node, g):
        node = self.find(node)
        if g not in self.next[node]:
            if len(self.objects) >= MAX_NODES:
                raise Refused(f"the check in the model did not list the arrows from {self.objects[0]} within the limit ({MAX_NODES} nodes)")
            self.next[node][g] = len(self.objects)
            self.objects.append(self.category.arrows[g][1])
            self.words.append((g,) + self.words[node])
            self.same.append(len(self.same))
            self.next.append({})
        return self.find(self.next[node][g])

    def trace(self, node, path):
        for g in reversed(path):
            node = self.apply(node, g)
        return self.find(node)

    def identify(self, one, two):
        waiting = [(one, two)]
        while waiting:
            keep, drop = sorted(map(self.find, waiting.pop()))
            if keep != drop:
                self.same[drop] = keep
                for g, after in self.next[drop].items():
                    if g in self.next[keep]:
                        waiting.append((self.next[keep][g], after))
                    else:
                        self.next[keep][g] = after

    def to(self, target):
        return [n for n in range(len(self.objects)) if self.find(n) == n and self.objects[n] == target]


def read_term(words, i):
    """(the term at words[i], the place after it); an application is a tuple."""
    if words[i] != "(":
        return words[i], i + 1
    parts, i = [], i + 1
    while words[i] != ")":
        part, i = read_term(words, i)
        parts.append(part)
    return tuple(parts), i + 1


class Model:
    """Reads the text of a theory file of the factory again and checks its rules in the presheaves on the category.

    Independent of the rest: the arrows come from the equations of the input by `Arrows`, not from the completed rules; the
    rules come from the written text, not from `TermRules`. Every function of the text is evaluated on the sets y(c)(d) of the
    arrows d -> c, for each object d.
    Not independent: the reader of the input; `terminal_block`, the text of the induction rule, which is compared and not
    evaluated (it is true for a presheaf with one element at every object, and that is checked); and `named`, which only says
    which closed elements to try: the rules are checked for them. The rules of the library std/ are not checked here."""

    def __init__(self, category):
        self.category, self.objects = category, category.objects
        self.arrows = {a: Arrows(category, a) for a in category.objects}
        self.homs = {(a, b): self.arrows[a].to(b) for a in self.objects for b in self.objects}
        self.report = []

    def compose(self, a, f, b, g):
        """g after f, for f : a -> b and g from b; for x = g in y(c)(b) this is the restriction of x along f."""
        return self.arrows[a].trace(f, self.arrows[b].words[g])

    def require(self, fact, message):
        if not fact:
            raise ModelError(message)

    def check_category(self):
        objects, homs, compose = self.objects, self.homs, self.compose
        for a, b in itertools.product(objects, repeat=2):
            for f in homs[a, b]:
                self.require(compose(a, 0, a, f) == f == compose(a, f, b, 0), f"an identity of {a} or {b} is none")
        triples = 0
        for a, b, c, d in itertools.product(objects, repeat=4):
            for f, g in itertools.product(homs[a, b], homs[b, c]):
                gf = compose(a, f, b, g)
                for h in homs[c, d]:
                    triples += 1
                    self.require(compose(a, gf, c, h) == compose(a, f, b, compose(b, g, c, h)), f"composition from {a} to {d} is not associative")
        self.report.append(f"in the presheaf model, on arrows listed from the equations alone ({count(sum(map(len, homs.values())), 'arrow')}): "
                           f"identities, and associativity for {count(triples, 'triple')}, so each object gives a presheaf;")

    def check_naturality(self):
        squares = 0
        for g, (a, b) in self.category.arrows.items():
            for d, e in itertools.product(self.objects, repeat=2):
                for x, h in itertools.product(self.homs[d, a], self.homs[e, d]):
                    squares += 1
                    self.require(self.compose(e, h, d, self.arrows[d].apply(x, g)) == self.arrows[e].apply(self.compose(e, h, d, x), g),
                                 f"{g} is not natural at {e} -> {d}")
        self.report.append(f"every function of an arrow is a natural map ({count(squares, 'square')});")

    def check_normal_forms(self, homs):
        """The arrows of the completed rules are the arrows listed here: both ways to compute the category agree."""
        for (a, b), paths in homs.items():
            found = [self.arrows[a].trace(0, path) for path in paths]
            self.require(sorted(found) == self.homs[a, b], f"the completed rules give other arrows {a} -> {b}")
        self.report.append("the completed rules give the same arrows;")

    def check_empty(self):
        """An element of a type in the empty context is a family of elements, one at every object, that agree under restriction."""
        empty = {d: [] for d in self.objects}
        self.require(not list(itertools.product(*empty.values())), "Empty has an element")
        self.report.append("Empty (std/unit.obt), the presheaf without elements, has no closed element, because there is an object.")

    def point(self, d, t):
        self.require(len(self.homs[d, t]) == 1, f"{t} gets a point, but there are {len(self.homs[d, t])} arrows {d} -> {t}")
        return self.homs[d, t][0]

    def evaluate(self, term, d, variables, consts):
        if isinstance(term, tuple):
            self.require(len(term) == 2 and term[0] in self.category.arrows, f"not understood: {term}")
            x = self.evaluate(term[1], d, variables, consts)
            self.require(self.arrows[d].objects[x] == self.category.arrows[term[0]][0], f"{term} has no type")
            return self.arrows[d].apply(x, term[0])
        if term in variables:
            return variables[term]
        self.require(term in consts, f"unknown name {term}")
        return consts[term][d]

    def check_text(self, text, named):
        words = tokens(re.sub(r"(?m)^use .*$", "", text))
        blocks, start = [], 0
        for i, word in enumerate(words):
            if word == ";" and (i + 1 == len(words) or words[i + 1] in ("Type", "Const", "Schema")):
                blocks.append(words[start:i])
                start = i + 1
        self.require(start == len(words), "the text does not end with a block")
        terminals = []
        types = [b[1] for b in blocks if b[0] == "Type"]
        self.require(types == self.objects, "the types are not the objects")
        for block in blocks:
            if block[0] == "Type" and block + [";"] != tokens(proved_category.object_block(block[1])):
                self.require(block + [";"] == tokens(terminal_block(block[1], variables(self.category))), f"the rules of {block[1]} are not those of a type with one element")
                terminals.append(block[1])
        consts = {t + "_point": {d: self.point(d, t) for d in self.objects} for t in terminals}
        if terminals:
            self.report.append(f"{', '.join(terminals)} has exactly one element at every object, so its induction rule holds;")
        for name, (_, path) in named.items():
            consts[name] = {d: self.arrows[d].trace(self.point(d, terminals[0]), path) for d in self.objects}
        rules = instances = 0
        for block in blocks:
            if block[0] == "Const":
                rules, instances = self.check_constants(block, consts, named)
            elif block[0] == "Schema" and block[1] in {e[0] for e in self.category.equations + self.category.theorems}:
                rest = block[2:block.index(":=")]
                cut = rest.index(")") + 1
                statement, _ = read_term(rest, cut + 1)
                self.holds(rest[:cut], statement[2], statement[3], statement[1], consts, block[1])
        self.report.append(f"every computation rule holds for every element at every object ({count(rules, 'rule')}, {count(instances, 'instance')}), "
                           "and so do the equations of the input;")

    def holds(self, premise, left, right, kind, consts, name):
        """Is left = right, elements of `kind`, true at every object, for every value of the variable of the premise?"""
        count = 0
        variable, source = (premise[1], premise[3]) if premise else (None, None)
        for d in self.objects:
            for x in self.homs[d, source] if premise else [None]:
                count += 1
                one, two = (self.evaluate(side, d, {variable: x}, consts) for side in (left, right))
                self.require(self.arrows[d].objects[one] == kind == self.arrows[d].objects[two], f"{name}: a side is no element of {kind}")
                self.require(one == two, f"{name} does not hold at the object {d}" + (f" for the arrow {shown(self.arrows[d].words[x])}" if premise else ""))
        return count

    def check_constants(self, block, consts, named):
        cut = block.index("Computation") if "Computation" in block else block.index("End")
        found, rules, instances, i = {}, 0, 0, 0
        while i < cut:  # "Const" or "and", NAME, the premise, the typing
            end = block.index(";", i)
            name, typing = block[i + 1], block[i + 2:end]
            found[name] = (typing[3], typing[-1]) if "|-" in typing else (None, typing[-1])
            i = end + 1
        expected = {**self.category.arrows, **{name: (None, obj) for name, (obj, _) in named.items()}}
        self.require(found == expected, "the functions are not the arrows")
        for name, (obj, _) in named.items():
            for d, e in itertools.product(self.objects, repeat=2):
                for h in self.homs[e, d]:
                    self.require(self.arrows[d].objects[consts[name][d]] == obj and self.compose(e, h, d, consts[name][d]) == consts[name][e],
                                 f"{name} is no closed element of {obj}")
        i = cut + 1
        while i < len(block) and block[i] != "End":
            end = block.index(";", i)
            rule = block[i:end]
            premise = rule[:rule.index("|-")] if "|-" in rule else []
            left, j = read_term(rule, len(premise) + bool(premise))
            right, k = read_term(rule, j + 1)
            rules += 1
            instances += self.holds(premise, left, right, rule[k + 1], consts, "the rule " + " ".join(rule))
            i = end + 1
        return rules, instances


def check_model(category, text, named=None, homs=None):
    """What the presheaf model confirms about the text of a theory file; ModelError if something in it is false there."""
    model = Model(category)
    model.check_category()
    if homs is not None:
        model.check_normal_forms(homs)
    model.check_naturality()
    model.check_text(text, named or {})
    model.check_empty()
    return model.report


# ==== the command ====

def generate(text, source="INPUT.cat", directory=REPO):
    """The theory file for the text of a presentation, to stand in `directory`."""
    category = read_category(text)
    paths = Paths(category, complete(category))
    terms = TermRules(category, paths)
    theory = write_theory(category, paths, terms, None, source, directory)
    if not paths.finite:
        return theory
    # [WHY] Twice: the check reads the rules that are written, and the comment says what it answered. The two texts differ in the comment only.
    checked = check_model(category, theory, terms.named, paths.homs)
    return write_theory(category, paths, terms, checked, source, directory)


def save(path, text, check):
    """Write the file; with `check` only if the type checker accepts it."""
    staged = path + ".staged.obt"  # the command looks at the extension
    with open(staged, "w", encoding="ascii") as f:
        f.write(text)
    try:
        if check:
            done = subprocess.run([os.path.join(REPO, "obelisk"), "compile", staged], capture_output=True, text=True, check=False)
            print(done.stdout.replace(staged, path), end="")
            if done.returncode != 0:
                raise FactoryError(f"the type checker does not accept the file\n{done.stderr}")
        os.replace(staged, path)
    finally:
        if os.path.exists(staged):
            os.remove(staged)


def save_proved(source, output):
    """Write the theory of a category with proved laws. The type checker compares the proofs with the laws, so it decides about the input."""
    theory = proved_category.write(source, os.path.dirname(os.path.abspath(output)))
    try:
        save(output, theory, True)
    except FactoryError as problem:
        raise Refused(f"the type checker rejects the theory; the blocks above whose name begins with holds_ say which law is not proved\n{problem}") from problem


def main(arguments=None):
    parser = argparse.ArgumentParser(description="A type theory (.obt) from a presentation of a category (.cat).")
    parser.add_argument("input", nargs="?", help="the presentation (.cat), or a category with proved laws (.obt)")
    parser.add_argument("-o", "--output")
    parser.add_argument("--check", action="store_true", help="write the file only if the type checker accepts it")
    parser.add_argument("--simplexes", type=int, metavar="N", help="write the presentation of the simplexes up to dimension N instead")
    options = parser.parse_args(arguments)
    if (options.input is None) == (options.simplexes is None):
        parser.error("expected INPUT.cat, INPUT.obt or --simplexes N")
    if options.simplexes is not None:
        if options.simplexes < 0:
            parser.error("N is at least 0")
        if options.output:
            save(options.output, simplexes(options.simplexes), False)
        else:
            print(simplexes(options.simplexes), end="")
        return 0
    base, extension = os.path.splitext(options.input)
    proved = extension == ".obt"
    output = options.output or base + ("_theory.obt" if proved else ".obt")
    try:
        if os.path.abspath(output) == os.path.abspath(options.input):
            raise Refused("the output would replace the input")
        if proved:
            save_proved(options.input, output)
            print(f"written: {output}")
            return 0
        with open(options.input, encoding="utf-8") as f:
            text = f.read()
        theory = generate(text, os.path.basename(options.input), os.path.dirname(os.path.abspath(output)))
        save(output, theory, options.check)
    except (Refused, proved_category.NotProved) as problem:
        print(f"{options.input}: refused: {problem}", file=sys.stderr)
        return 1
    except (OSError, UnicodeDecodeError) as problem:
        print(f"{options.input}: {problem}", file=sys.stderr)
        return 1
    except (FactoryError, ModelError) as problem:
        print(f"{options.input}: nothing was written, the factory made a mistake: {problem}", file=sys.stderr)
        return 2
    print(f"written: {output}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
