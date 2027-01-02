#!/usr/bin/env python3
r"""Local notation in theory files (.obt): written out here, before the type checker reads the text.

  python3 tools/theory_notation.py FILE.obt     # the file as the type checker reads it

  Section (K : OrderedField) ;                  each block up to the End takes K as its first parameter
  let R := (ring K) ;                           a local name; let inv x := (finv K x) ; has a parameter
  let x + y := (radd R x y) ;                   an infix sign: = ≠ < <= + - * /, or - x, or |x|
  let x +_E y := (gadd (vecs E) x y) ;          a sign with a subscript, which is a parameter: a +_F b, |a|_F, 0_F
  let (c : S) \Scaling_E (x : (V E)) := t ;     a number times a vector: c \Scaling_E x, or c x where the declared types show it
  Schema NAME (x y : F) ... := PROOF where a := t and b := u ;     names for this block alone
  calc a = b by p = c by sym q = d by r at t    a chain of equalities, each step with its reason; also with =_E,
                                                and with <= and < beside =: calc a <= b by p < c by q proves a < c
  proof STEP ... show A by t qed                a proof in named steps, each with its reason:
      take (x y : A) (h : B)   assume h : B     what follows is proved for any x and y, and under h
      take x y   assume h                       the same, where the statement shows the types
      have h : B by t                           a fact, checked as it is stated
      obtain x where h : B and k : C by t       from t, a proof of (Exists (x : A) * (And B C)); also (x : A), and h without : B
      let a := t                                a local name for the steps below
      show (Exists (x : A) * (Both B C)) with t by p and q       the element t, and a reason for each part; also in have
  calc a = b by algebra                         a = b by the laws of a commutative ring or an abelian group; also have h : a = b by algebra
  End ;
  Example NAME of DEFINITION (x : A) ... : A := PROOF ;            a theorem that shows the definition at work; Counterexample: its limit
  (Forall (x y : A) (h : B) -> C)               a binder with several variables
  Notation field (K : OrderedField) ; let ... End ;                a set of names, which open field K ; brings into a Section

What a proof may leave out besides, (fle_trans p q) or _, is found later, with the types: program/obt/obt_fill.ML.

[WHY] The type checker keeps its small language: it never sees these forms, so an error here can make a proof fail or state
something else than meant, but it proves nothing false. The command above prints what is checked. No line changes its
number, and a block that uses none of the forms stays as it is written.
The language: docs/reference/syntaxes/obt_file_syntax.tex, "Local notation". tools/theory_files.py calls `written_out`.
"""
import itertools
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from tools import theory_algebra  # noqa: E402

TOKEN = re.compile(r'(?P<skip>\s+|#[^\n]*)|(?P<string>"(?:[^"\\\n]|\\.)*")'
                   r"|(?P<name>(?!\\Scaling(?![A-Za-z]))\\[A-Za-z]+(?:_(?:\{\w+\}|[A-Za-z0-9]))?|[A-Za-z]_\{\w+\}|[A-Za-z0-9_']+)"
                   r"|(?P<mark>(?:\\Scaling|≠|/=|<=|[=<+\-*/|])_[A-Za-z0-9']+|\\Scaling|:=|->|=>|=COMP=|\|-|≠|/=|<=|[():;.*|\-<=+/])")
SCALING = "\\Scaling"                                           # shown as a dot; decision mktd3/scaling
LEVELS = [("=", "≠", "<", "<="), ("+", "-"), ("*", "/", SCALING)]       # the loosest first; the first level is not repeated
SIGNS = {sign for level in LEVELS for sign in level}
BLOCKS = {"Type", "Const", "Axm", "Schema", "Thm", "abbrevType", "abbrevFm", "abbrevTerm", "abbrevPrf", "discouraged", "checked"}
WITH_TERMS = BLOCKS - {"Type", "Const", "discouraged", "checked"}
EXAMPLES = {"Example", "Counterexample"}                       # theorems about one definition; decision mktd3/examples
FALSEHOODS = (("atom", "False"), ("atom", "Empty"))             # A -> False says that A does not hold, as (Not A) does
# These words end a term. Outside of the new forms they are names like any other.
ENDS = {"where", "and", "by", "at", "in"}
STEPS = {"take", "assume", "have", "obtain", "let", "show"}      # these too, between proof and qed
NUMBERED = re.compile(r"([0-9]+_)([A-Za-z0-9']+)")             # 0_E


def split(word):
    """A sign without its subscript, and the subscript: +_E gives +_ and E, + gives + and "". """
    sign, line, subscript = word.partition("_")
    return (sign + line, subscript) if sign in SIGNS or sign == "|" else (word, "")


def base(word):
    return split(word)[0].rstrip("_")


class NotationError(Exception):
    """A form that cannot be written out."""


# ---- terms ----
# ("atom", w): a name, a numeral or a string. ("app", [t, ...]). ("abs", [x, ...], t): an argument (x. y. t).
# ("bind", h, x, A, separator, t): (h (x : A) -> t). Only before `expand`: ("sign", s, [t, ...]) ("calc", t, [step, ...], s)
# and ("proof", [step, ...]), see Reader.proof. A sign with a subscript is s = "+_", and the subscript is its last argument. In calc, s is the subscript of =, or "".

def shown(t):
    if t[0] == "atom":
        return t[1]
    if t[0] == "app":
        return "(" + " ".join(map(shown, t[1])) + ")"
    if t[0] == "abs":
        return "(" + "".join(x + ". " for x in t[1]) + shown(t[2]) + ")"
    _, head, x, a, separator, body = t
    return f"({head} ({x} : {shown(a)}) {separator} {shown(body)})"


def free(t):
    if t[0] == "atom":
        return {t[1]}
    if t[0] == "app":
        return set().union(*map(free, t[1]))
    if t[0] == "abs":
        return free(t[2]) - set(t[1])
    return {t[1]} | free(t[3]) | (free(t[5]) - {t[2]})


def substitute(t, put):
    """t with terms for its free names; a bound name of t that occurs in one of these terms is renamed."""
    put = {x: u for x, u in put.items() if x in free(t)}
    if not put:
        return t
    if t[0] == "atom":
        return put[t[1]]
    if t[0] == "app":
        return ("app", [substitute(u, put) for u in t[1]])
    names, body = (t[1], t[2]) if t[0] == "abs" else ([t[2]], t[5])
    inside = {x: u for x, u in put.items() if x not in names}
    taken, renamed = set().union(free(body), *map(free, inside.values())), []
    for x in names:
        renamed.append(new_name(x, taken | set(renamed)) if any(x in free(u) for u in inside.values()) else x)
    body = substitute(body, {**inside, **{x: ("atom", y) for x, y in zip(names, renamed) if x != y}})
    if t[0] == "abs":
        return ("abs", renamed, body)
    head = put.get(t[1], ("atom", t[1]))
    if head[0] != "atom":
        raise NotationError(f"{t[1]} binds a variable, so only a name can stand for it")
    return ("bind", head[1], renamed[0], substitute(t[3], put), t[4], body)


def new_name(x, taken):
    return next(y for y in itertools.chain([x], (f"{x}{i}" for i in itertools.count(1))) if y not in taken)


def same(t, u):
    """Equal up to the names of bound variables."""
    if t[0] != u[0]:
        return False
    if t[0] == "atom":
        return t[1] == u[1]
    if t[0] == "app":
        return len(t[1]) == len(u[1]) and all(map(same, t[1], u[1]))
    xs, ys = (t[1], u[1]) if t[0] == "abs" else ([t[2]], [u[2]])
    if len(xs) != len(ys) or t[0] == "bind" and (t[1] != u[1] or not same(t[3], u[3])):
        return False
    taken, zs = free(t[-1]) | free(u[-1]) | set(xs) | set(ys), []
    for x in xs:
        zs.append(new_name(x, taken | set(zs)))
    return same(*(substitute(v[-1], {x: ("atom", z) for x, z in zip(names, zs)}) for v, names in ((t, xs), (u, ys))))


# ---- names in scope ----

class Scope:
    """bound: name -> a number for its binder. lets: name or sign -> (parameters, term, the binders of its free names, sides);
    sides: the types of the two sides of a scaling, or None. types: a bound name -> (its type written out, the binders of the
    free names of this type), where the text gives a type. symbols: the declared names, which no local name may take."""

    def __init__(self, bound=None, lets=None, types=None, symbols=frozenset()):
        self.bound, self.lets, self.types, self.symbols = bound or {}, lets or {}, types or {}, symbols

    count = itertools.count()

    def binding(self, *names, of=None):
        """The scope with these names bound; of: the type of each of them, written out."""
        types = {x: t for x, t in self.types.items() if x not in names}
        if of is not None and of != LEFT_OUT:
            types.update({x: (of, {y: self.bound.get(y) for y in free(of)}) for x in names})
        return Scope({**self.bound, **{x: next(Scope.count) for x in names}}, self.lets, types, self.symbols)

    def letting(self, name, parameters, term, sides=None):
        """The scope with one more local name; `term` is written out."""
        if name in self.bound:
            raise NotationError(f"{name} is a parameter here, so it cannot be a local name too")
        binders = {x: self.bound.get(x) for x in free(term).union(*map(free, sides or ())) - set(parameters)}
        subscript = split(name.removeprefix("prefix ").removeprefix("|x"))[1]
        if subscript:
            binders[subscript] = self.bound.get(subscript)
        return Scope(self.bound, {**self.lets, name: (parameters, term, binders, sides)}, self.types, self.symbols)

    def type_of(self, t):
        """The type of a term, written out, where the declarations show it; NUMBER for a numeral or a norm; else None."""
        kind = t[0]
        if kind == "atom":
            if t[1] in self.bound:
                a, binders = self.types.get(t[1], (None, {}))
                return a if all(self.bound.get(x) == b for x, b in binders.items()) else None
            return NUMBER if re.fullmatch(r"[0-9]+(_[A-Za-z0-9']+)?", t[1]) else None
        if kind == "app" and len(t[1]) == 2:
            a = self.type_of(t[1][0])
            if a and a[0] == "bind" and a[1] == "Pi":
                return a[5] if a[2] not in free(a[5]) else None
            # a multiple, c x; a T of the type (Fun K E F) is no number, though its type is not written as a Pi
            return self.type_of(t[1][1]) if a and any(self.is_number(a, value) for value in self.lets.values()) else None
        if kind != "sign" or t[1].rstrip("_") in LEVELS[0]:
            return None
        if t[1].startswith("|"):
            return NUMBER
        sides = t[2][:-1] if t[1].endswith("_") else t[2]
        if t[1].rstrip("_") == SCALING:
            return self.type_of(sides[1])
        found = [a for a in map(self.type_of, sides) if a]
        return next((a for a in found if a != NUMBER), NUMBER if len(found) == len(sides) else None)

    def is_number(self, a, value):
        """Whether a is the type of the left side of this scaling."""
        parameters, _, binders, sides = value
        return bool(sides) and all(self.bound.get(y) == binder for y, binder in binders.items()) and (
            a == NUMBER or matches(sides[0], a, parameters[2:], {}))

    def scaling(self, c, x):
        """c x as a scaling, or None: then c is applied to x.
        [WHY] A number is no function, so where c is one, c x has one meaning only. What the declared types do not show is
        not guessed: a c of unknown type stays a function, and for an x of unknown type the text must name the space."""
        a = self.type_of(c)
        if not a:
            return None
        b, found, number = self.type_of(x), [], False
        for name, value in self.lets.items():
            if not self.is_number(a, value):
                continue
            (parameters, _, _, sides), put, number = value, {}, True
            if b and b != NUMBER and matches(sides[1], b, parameters[2:], put) and len(put) == len(parameters) - 2:
                found.append((name, [put[y] for y in parameters[2:]]))
        if len(found) == 1:
            return self.use(found[0][0], [expand(c, self), expand(x, self), *found[0][1]])
        if number:
            raise NotationError(f"the space after a number is a scaling, but the declared types show "
                                f"{'more than one space' if found else 'no space'} for what follows: write {SCALING}, with its subscript")
        return None

    def local(self, name):
        return None if name in self.bound else self.lets.get(name)

    def use(self, name, arguments):
        """What the local name stands for, with these arguments."""
        parameters, term, binders, _ = self.lets[name]
        for x, binder in binders.items():
            # [WHY] A name of the definition must mean here what it meant there.
            if self.bound.get(x) != binder:
                raise NotationError(f"{name.split()[-1]} stands for a term with {x}, but {x} has another meaning here: rename the variable")
        if len(arguments) < len(parameters):
            raise NotationError(f"{name} takes {len(parameters)} argument(s): write ({name} ...)")
        term = substitute(term, dict(zip(parameters, arguments)))
        rest = arguments[len(parameters):]
        if not rest and term[0] == "app" and len(term[1]) == 1:    # (c) alone is c
            return term[1][0]
        return ("app", [term, *rest]) if rest else term

    def sign(self, sign, arguments, subscript=""):
        """subscript: as it is written; what a sign means with this subscript goes before what it means with any."""
        name = {"-": "prefix -", "|": "|x|"}[sign] if len(arguments) == 1 else sign
        if subscript and f"{name}_{subscript}" in self.lets:
            name = f"{name}_{subscript}"
        elif subscript:
            name, arguments = name + "_", [*arguments, expand(("atom", subscript), self)]
        if name not in self.lets:
            raise NotationError(f"no notation {name} here: a let or an open declares it")
        return self.use(name, arguments)


LEFT_OUT = ("atom", "_")  # an argument or a type that program/obt/obt_fill.ML finds
NUMBER = ("number",)      # the type of a numeral, before one knows of which field


def matches(pattern, t, holes, put):
    """Whether t is the pattern with terms for the holes, which `put` receives."""
    if pattern[0] == "atom" and pattern[1] in holes:
        return same(put.setdefault(pattern[1], t), t)
    if pattern[0] == t[0] == "app" and len(pattern[1]) == len(t[1]):
        return all(matches(p, u, holes, put) for p, u in zip(pattern[1], t[1]))
    return same(pattern, t)


def expand(t, scope):
    kind = t[0]
    if kind == "atom":
        if scope.local(t[1]):
            return scope.use(t[1], [])
        number = t[1] not in scope.bound and NUMBERED.fullmatch(t[1])
        return scope.use(number[1], [expand(("atom", number[2]), scope)]) if number and number[1] in scope.lets else t
    if kind == "app":
        head, arguments = t[1][0], [expand(u, scope) for u in t[1][1:]]
        # [WHY] Before the local names, because 1 is one: 1 x is a scaling too.
        scaled = scope.scaling(head, t[1][1]) if arguments and any(value[3] for value in scope.lets.values()) else None
        if scaled and len(arguments) > 1:
            raise NotationError("a number stands before two terms: write parentheses around the scaling")
        if scaled:
            return scaled
        if head[0] == "atom" and scope.local(head[1]):
            return scope.use(head[1], arguments)
        return ("app", [expand(head, scope), *arguments])
    if kind == "abs":
        return ("abs", t[1], expand(t[2], scope.binding(*t[1])))
    if kind == "bind":
        _, head, x, a, separator, body = t
        if scope.local(head):
            raise NotationError(f"{head} is a local name, so it binds no variable")
        a = expand(a, scope)
        return ("bind", head, x, a, separator, expand(body, scope.binding(x, of=a)))
    if kind == "sign":
        subscript = t[2][-1][1] if t[1].endswith("_") else ""
        return scope.sign(t[1].rstrip("_"), [expand(u, scope) for u in (t[2][:-1] if subscript else t[2])], subscript)
    if kind == "proof":
        return in_steps(t[1], scope)
    steps = [(relation, (expand(u, scope), back, expand(p, scope), place and expand(place, scope), a and expand(a, scope)))
             for relation, u, back, p, place, a in t[2]]
    return ordered(expand(t[1], scope), steps, scope, t[3])


def stated(h, a, proof, rest):
    """rest, which may cite h, with this proof of a for h. [WHY] An applied fn, so the type checker compares the proof with a."""
    return ("app", [("bind", "fn", h, a, "=>", rest), proof])


def in_steps(steps, scope):
    """proof ... qed: the steps from here on, as one term."""
    (word, *step), rest = steps[0], steps[1:]
    if word == "show":
        a = expand(step[0], scope)
        shown_by = reason(a, *step[1], scope)
        # [WHY] both names the two parts that it proves, so the statement is not written again: comparing it a second time can take
        # all steps that the type checker allows for a theorem.
        return shown_by if shown_by[1][0] == ("atom", "both") and len(step[1][1]) > 1 else stated("this", a, shown_by, ("atom", "this"))
    if word == "take":
        x, a = step[0], expand(step[1], scope)
        return ("bind", "fn", x, a, "=>", in_steps(rest, scope.binding(x, of=a)))
    if word == "have":
        h, a = step[0], expand(step[1], scope)
        return stated(h, a, reason(a, *step[2], scope), in_steps(rest, scope.binding(h, of=a)))
    if word == "let":
        return in_steps(rest, let(scope, step[0]))
    x, of, facts, proof = step
    names = [x, *(h for h, _ in facts)]
    if len(set(names)) < len(names):
        raise NotationError(f"obtain {x}: two of the names are the same")
    of, proof = of and expand(of, scope), expand(proof, scope)
    inside = scope.binding(x, of=of)
    # [WHY] A name with a dot is no name of the format, so it is no name of the text either; `settled` replaces it.
    whole = facts[0][0] if len(facts) == 1 else "p."
    inside = inside.binding(whole)
    parts, left = [], ("atom", whole)
    for i, (h, a) in enumerate(facts):
        last = i == len(facts) - 1
        parts.append((h, a, left if last else ("app", [("atom", "fst"), left])))
        left = ("app", [("atom", "snd"), left])
    found = []
    for h, a, part_of in parts:
        if a is not None:
            a = expand(a, inside)
            found.append((h, a, part_of))
            inside = inside.binding(h, of=a)
        elif h != whole:
            inside = inside.letting(h, [], part_of)
    body = in_steps(rest, inside)
    for h, a, part_of in reversed(found):
        body = stated(h, a, part_of, body)
    if of:
        # [WHY] The name is not _, which stands for an argument that is left out
        body = stated(new_name("typed", every_name(body)), of, ("atom", x), body)
    if whole == "p.":
        whole = new_name("p", every_name(body) | {x})
        body = substitute(body, {"p.": ("atom", whole)})
    return ("app", [("atom", "exists_elim"), ("abs", [x, whole], body), proof])


def reason(a, elements, proofs, scope):
    """with t ... by p and q ...: a proof of a, which is written out. [WHY] exists_intro, both and pair repeat what they prove; here it is
    read from the statement, so the statement has to show the quantifier or the conjunction and not only a name for it."""
    use = lambda name, *rest: ("app", [("atom", name), *rest])
    if elements:
        if a[0] != "bind" or a[1] != "Exists":
            raise NotationError(f"with: {shown(a)} is not written as (Exists (x : A) * B)")
        t = expand(elements[0], scope)
        return use("exists_intro", ("abs", [a[2]], a[5]), t, reason(substitute(a[5], {a[2]: t}), elements[1:], proofs, scope))
    if proofs == [ALGEBRA] and "algebra" not in scope.bound:
        if a[0] != "app" or a[1][0] != ("atom", "Id") or len(a[1]) != 4:
            raise NotationError(f"by algebra: {shown(a)} is no equality")
        kind, left, right = a[1][1:]
        return inside(kind, left, right, *algebra_at(left, right, difference(left, right) or ()))
    p = expand(proofs[0], scope)
    if len(proofs) == 1:
        return p
    if a[0] == "app" and a[1][0] == ("atom", "Both") and len(a[1]) == 3:
        return use("both", a[1][1], a[1][2], p, reason(a[1][2], [], proofs[1:], scope))
    if a[0] == "bind" and a[1] == "And":
        return use("pair", ("abs", [a[2]], a[5]), p, reason(substitute(a[5], {a[2]: p}), [], proofs[1:], scope))
    raise NotationError(f"by ... and ...: {shown(a)} is not written as (Both A B) or (And (h : A) * B)")


ALGEBRA = ("atom", "algebra")


def algebra(a, b):
    """(the type of a and b, a proof of a = b by the laws of a ring or a group), see theory_algebra.py"""
    try:
        return theory_algebra.equal(a, b, shown, new_name("u", free(a) | free(b)))
    except theory_algebra.AlgebraError as error:
        raise NotationError(f"by algebra: {error}") from error


def algebra_at(left, right, path):
    """(path, type, proof) for the smallest part along the path where the laws give the equality.
    [WHY] 0 * a = 0 * b holds though a = b does not, so a larger part is tried where a smaller one fails."""
    for k in range(len(path), -1, -1):
        try:
            return path[:k], *algebra(part(left, path[:k]), part(right, path[:k]))
        except NotationError as error:
            failed = error
    raise failed


def every_name(t):
    """The free and the bound names of a term."""
    if t[0] == "atom":
        return {t[1]}
    if t[0] == "app":
        return set().union(*map(every_name, t[1]))
    return set(t[1]) | every_name(t[2]) if t[0] == "abs" else {t[1], t[2]} | every_name(t[3]) | every_name(t[5])


# relation -> the theorems that join its steps, of texts/common/ordered_field.obt: <= with <=, < with <=, <= with <, and = as <=
ORDERS = {"fle": ("fle_trans", "flt_le_trans", "fle_lt_trans", "fle_of_eq")}


def ordered(first, steps, scope, subscript):
    """calc with = and, if there are any, <= and <. The result is < if one step is."""
    if all(relation == "=" for relation, _ in steps):
        return chain(first, [step for _, step in steps], scope, subscript)
    order = scope.sign("<=", [first, first], subscript)
    if order[0] != "app" or order[1][0][0] != "atom" or order[1][0][1] not in ORDERS or not same(("app", order[1][-2:]), ("app", [first, first])):
        raise NotationError(f"calc has no theorems for the order {shown(order)}")
    trans, lt_le, le_lt, of_eq = ORDERS[order[1][0][1]]
    use = lambda name, *rest: ("app", [("atom", name), *order[1][1:-2], *rest])
    joined, left = [], first                  # (relation, left side, right side, proof); neighbouring equalities are one step
    for strict_or_equal, group in itertools.groupby(steps, key=lambda s: s[0] if s[0] == "=" else object()):
        group = [step for _, step in group]
        right = group[-1][0]
        if strict_or_equal == "=":
            joined.append(("<=", left, right, use(of_eq, left, right, chain(left, group, scope, subscript))))
        else:
            joined.append((None, left, right, group[0][2]))
        left = right
    kinds = iter([r for r, _ in steps if r != "="])
    joined = [(relation or next(kinds), *step) for relation, *step in joined]
    relation, a, b, proof = joined[-1]
    for before, a, middle, p in reversed(joined[:-1]):
        if before == "<" and relation == "<":
            proof = ("app", [("atom", "fst"), proof])      # x < y is x <= y and x ≠ y
        name = lt_le if before == "<" else le_lt if relation == "<" else trans
        proof, relation = use(name, a, middle, b, p, proof), "<" if "<" in (before, relation) else "<="
    return proof


def chain(first, steps, scope, subscript):
    """calc: the steps put together by eq_trans, eq_map and eq_sym of texts/common/equality.obt."""
    equality = scope.lets.get(f"=_{subscript}" if subscript else "=") or scope.lets.get("=_" if subscript else "=")
    if not equality or equality[1][0] != "app" or len(equality[1][1]) != 4 or equality[1][1][0] != ("atom", "Id") \
            or [("atom", x) for x in equality[0][:2]] != equality[1][1][2:]:
        raise NotationError("calc needs a notation let x = y := (Id A x y)")
    kind = scope.sign("=", [first, first], subscript)[1][1]
    eq = lambda name, *rest: ("app", [("atom", name), *rest])
    proofs, left = [], first
    for right, back, proof, place, of in steps:
        path = difference(left, right)
        if path is None:
            raise NotationError(f"calc: a step from {shown(left)} to the same term")
        if place is not None:
            path = next((path[:k] for k in range(len(path), -1, -1) if same(part(left, path[:k]), place)), None)
            if path is None:
                raise NotationError(f"calc: the step from {shown(left)} to {shown(right)} does not change a part {shown(place)}")
        if proof == ALGEBRA and "algebra" not in scope.bound:
            if back or place is not None:
                raise NotationError("calc: by algebra stands without sym and at")
            path, of, proof = algebra_at(left, right, path)
        a, b = part(left, path), part(right, path)
        if back:
            proof = eq("eq_sym", of or kind, b, a, proof)
        proofs.append((left, right, inside(kind, left, right, path, of or kind, proof)))
        left = right
    result = proofs[-1][2]
    for a, b, proof in reversed(proofs[:-1]):
        result = eq("eq_trans", kind, a, b, left, proof, result)
    return result


def inside(kind, left, right, path, of, proof):
    """left = right in the type kind, from the proof that their parts at the path, of the type `of`, are equal"""
    if not path:
        return proof
    u = new_name("u", free(left) | free(right))
    return ("app", [("atom", "eq_map"), of, kind, ("abs", [u], replaced(left, path, ("atom", u))), part(left, path), part(right, path), proof])


def difference(t, u):
    """The path to the smallest part that contains every difference; None: there is none.
    [WHY] It goes to arguments only, and not below a bound variable: eq_map could not name one."""
    if same(t, u):
        return None
    if t[0] == u[0] == "app" and len(t[1]) == len(u[1]):
        apart = [i for i, pair in enumerate(zip(t[1], u[1])) if not same(*pair)]
        if len(apart) == 1 and apart[0] > 0 and t[1][apart[0]][0] != "abs" and u[1][apart[0]][0] != "abs":
            return (apart[0], *difference(t[1][apart[0]], u[1][apart[0]]))
    return ()


def part(t, path):
    for i in path:
        t = t[1][i]
    return t


def replaced(t, path, u):
    if not path:
        return u
    return ("app", [replaced(v, path[1:], u) if i == path[0] else v for i, v in enumerate(t[1])])


# ---- reader ----

class Reader:
    def __init__(self, text, line=1):
        self.tokens, at = [], 0
        while at < len(text):
            m = TOKEN.match(text, at)
            if not m:
                raise NotationError(f"line {line}: unexpected character {text[at]}")
            if m.lastgroup != "skip":
                # /= is another way to write ≠, for a keyboard without this sign
                self.tokens.append((m.lastgroup, "≠" if m.group() == "/=" else m.group(), line, m.start(), m.end()))
            line, at = line + m.group().count("\n"), m.end()
        self.i, self.ends = 0, ENDS

    def word(self, k=0):
        return self.tokens[self.i + k][1] if self.i + k < len(self.tokens) else ""

    def named(self, k=0):
        return self.i + k < len(self.tokens) and self.tokens[self.i + k][0] == "name"

    def line(self):
        return self.tokens[min(self.i, len(self.tokens) - 1)][2]

    def fail(self, what):
        raise NotationError(f"expected {what}, found {self.word() or 'the end'}")

    def take(self, *words):
        if words and self.word() not in words:
            self.fail(" or ".join(words))
        self.i += 1
        return self.tokens[self.i - 1][1]

    def name(self):
        return self.take() if self.named() else self.fail("a name")

    # expression: signs between applications; (f a) * b may be written f a * b
    def expression(self, level=0):
        if self.word() == "calc" and self.named():
            return self.calc()
        if self.word() == "proof" and self.named():
            return self.proof()
        if level == len(LEVELS):
            return self.application()
        if level == 1 and base(self.word()) == "-":
            sign, subscript = self.sign()
            left = ("sign", sign, [self.application(), *subscript])
            if base(self.word()) in LEVELS[2]:
                # [WHY] - x * y is read in both ways, and the two are different terms.
                self.fail(f"parentheses around the - or the {self.word()}")
        else:
            left = self.expression(level + 1)
        while base(self.word()) in LEVELS[level]:
            sign, subscript = self.sign()
            left = ("sign", sign, [left, self.expression(level + 1), *subscript])
            if level == 0:
                break
        return left

    def sign(self):
        """The sign without its subscript, and the subscript as a list of terms: none or one."""
        sign, subscript = split(self.take())
        return sign, [("atom", subscript)] if subscript else []

    def begins_term(self):
        """[WHY] | is not here: in |f x| it closes, so the argument |x| is written (|x|). |- is one sign, so | -x| has a space."""
        return self.word() == "(" or self.i < len(self.tokens) and self.tokens[self.i][0] in ("name", "string") and self.word() not in self.ends

    def application(self):
        found = [self.term()]
        while self.begins_term():
            found.append(self.argument())
        return found[0] if len(found) == 1 else ("app", found)

    def term(self):
        if self.word() == "|":
            self.take()
            t = self.expression(1)
            if base(self.word()) != "|":
                self.fail("|")
            sign, subscript = self.sign()
            return ("sign", sign, [t, *subscript])
        if not self.begins_term():
            self.fail("a term")
        if self.word() != "(":
            return ("atom", self.take())
        self.take("(")
        if self.named() and self.variables(1):
            head, bound = self.name(), []
            while self.word() == "(":
                self.take("(")
                names = [self.name()]
                while self.named():
                    names.append(self.name())
                self.take(":")
                a = self.expression()
                self.take(")")
                bound += [(x, a) for x in names]
            separator, t = self.take("->", "=>", "*", "|"), self.expression()
            for x, a in reversed(bound):
                t = ("bind", head, x, a, separator, t)
        else:
            t = self.expression()
        self.take(")")
        return t

    def variables(self, k):
        """(x y ... : follows, k tokens from here."""
        if self.word(k) != "(" or not self.named(k + 1):
            return False
        while self.named(k + 1):
            k += 1
        return self.word(k + 1) == ":"

    def argument(self):
        if not (self.word() == "(" and self.named(1) and self.word(2) == "."):
            return self.term()
        self.take("(")
        names = []
        while self.named() and self.word(1) == ".":
            names.append(self.name())
            self.take(".")
        if len(set(names)) < len(names):
            raise NotationError(f"a variable is bound twice in ({'. '.join(names)}. ...)")
        t = ("abs", names, self.expression())
        self.take(")")
        return t

    def calc(self):
        """calc t = u by p = v by sym q at w in A, also with <= and <"""
        self.take("calc")
        first, steps = self.expression(1), []
        subscript = split(self.word())[1]
        signs = [sign + ("_" + subscript if subscript else "") for sign in ("=", "<=", "<")]
        while self.word() in signs or not steps:
            relation = base(self.take(*signs))
            right = self.expression(1)
            self.take("by")
            back = self.word() == "sym"
            if back and relation != "=":
                raise NotationError(f"calc: sym turns an equality around, and this step has {relation}")
            if back:
                self.take()
            proof, place, of = self.application(), None, None
            if relation == "=" and self.word() == "at":
                self.take()
                place = self.expression(1)
            if relation == "=" and self.word() == "in":
                self.take()
                of = self.application()
            steps.append((relation, right, back, proof, place, of))
        return ("calc", first, steps, subscript)

    def is_variable(self):
        """Whether a name follows that is no word of a step."""
        return self.named() and self.word() not in self.ends

    def proof(self):
        """proof ... qed as ("proof", [step, ...]): ("take", x, A), ("have", h, A, reason), ("let", definition), ("show", A, reason) and
        ("obtain", x, A or None, [(h, B or None), ...], t). [WHY] No semicolon stands between the steps, as in calc: a semicolon ends a declaration."""
        self.take("proof")
        outside, self.ends = self.ends, ENDS | STEPS | {"with", "qed"}
        steps = []
        while not steps or steps[-1][0] != "show":
            word = self.take(*sorted(STEPS))
            if word == "take":
                if self.word() != "(" and not self.is_variable():
                    self.fail("(x : A) or a name")
                while self.word() == "(" or self.is_variable():
                    for x, own, a in self.parameters() if self.word() == "(" else [(self.name(), [], LEFT_OUT)]:
                        if own:
                            raise NotationError(f"take: the type of {x} is written with Pi or Forall")
                        steps.append(("take", x, a))
            elif word == "assume":
                h = self.name()
                steps.append(("take", h, self.expression() if self.word() == ":" and self.take() else LEFT_OUT))
            elif word == "have":
                h = self.name()
                self.take(":")
                a = self.expression()
                steps.append(("have", h, a, self.reason()))
            elif word == "let":
                steps.append(("let", self.definition()))
            elif word == "obtain":
                (x, a), facts = self.side() if self.word() == "(" else (self.name(), None), []
                while self.word() == ("and" if facts else "where") or not facts:
                    self.take("and" if facts else "where")
                    h = self.name()
                    facts.append((h, self.expression() if self.word() == ":" and self.take() else None))
                self.take("by")
                steps.append(("obtain", x, a, facts, self.expression()))
            else:
                a = self.expression()
                steps.append(("show", a, self.reason()))
        self.take("qed")
        self.ends = outside
        return ("proof", steps)

    def reason(self):
        """with t ... by p and q ... as ([t, ...], [p, q, ...])"""
        elements, proofs = [], []
        if self.word() == "with":
            self.take()
            elements.append(self.term())
            while self.begins_term():
                elements.append(self.term())
        while not proofs or self.word() == "and":
            self.take("and" if proofs else "by")
            proofs.append(self.expression())
        return elements, proofs

    def parameters(self):
        """(x y : A) (f (x : A) : B) ... as (name, its own parameters, type); (x y : A) gives two."""
        found = []
        while self.word() == "(":
            self.take("(")
            names, own = [self.name()], []
            while self.named():
                names.append(self.name())
            while self.word() == "(" and len(names) == 1:
                self.take("(")
                x = self.name()
                self.take(":")
                own.append((x, self.expression()))
                self.take(")")
            self.take(":")
            a = self.expression()
            self.take(")")
            found += [(x, own, a) for x in names]
        return found

    def definition(self):
        """x + y := t, - x := t, |x| := t, (c : A) \\Scaling (x : B) := t or NAME x ... := t, as (name, parameters, t, sides).
        A subscript is the last parameter. sides: the types of the sides of a scaling, or None."""
        sides = None
        if self.word() == "(":
            (left, a), (name, subscript), (right, b) = self.side(), split(self.take(*self.scaling_sign())), self.side()
            parameters, sides = [left, right], (a, b)
        elif base(self.word()) == "-":
            name, subscript = split(self.take())
            name, parameters = "prefix " + name, [self.name()]
        elif self.word() == "|":
            self.take()
            parameters = [self.name()]
            if base(self.word()) != "|":
                self.fail("|")
            name, subscript = split(self.take())
            name = "|x" + name
        elif base(self.word(1)) in SIGNS:
            left, (name, subscript) = self.name(), split(self.take())
            parameters = [left, self.name()]
        else:
            name, subscript, parameters = self.name(), "", []
            if NUMBERED.fullmatch(name):
                name, subscript = NUMBERED.fullmatch(name).groups()
            while self.named():
                parameters.append(self.name())
        parameters += [subscript] if subscript else []
        if len(set(parameters)) < len(parameters):
            raise NotationError(f"two parameters of {name} have one name")
        self.take(":=")
        # [WHY] let f := (c) ; says that c is a function as a whole: then (f x) is c applied to x, ((c) x), and not the symbol c with the argument x.
        if self.word() == "(" and self.named(1) and self.word(2) == ")" and self.word(3) in (";", "and", "where"):
            self.take("(")
            whole = ("app", [("atom", self.name())])
            self.take(")")
            return name, parameters, whole, sides
        return name, parameters, self.expression(), sides

    def scaling_sign(self):
        return [self.word()] if base(self.word()) == SCALING else [SCALING]

    def side(self):
        """(x : A)"""
        self.take("(")
        x = self.name()
        self.take(":")
        a = self.expression()
        self.take(")")
        return x, a


def let(scope, definition):
    """[WHY] With C declared, let x +_C y defines the sign for this C only: then the numbers, the complex numbers and the
    vectors of any space can all have their +."""
    name, parameters, term, sides = definition
    # [WHY] With `where False := (Implies CH CH)` a reader would see a proof of False (GitHub #348). A Notation block may do it, for
    # the 0 and the 1 of a field: `open` names the block, in the Section where its names hold.
    if name in scope.symbols:
        raise NotationError(f"{name} is declared as a symbol or a theorem, so it cannot be a local name too")
    if name.endswith("_") and not parameters:
        raise NotationError(f"{name} ends with _, which takes the last letter of a sign like +_C: it needs a parameter")
    if name.endswith("_") and (parameters[-1] in scope.bound or parameters[-1] in scope.lets):
        name, parameters = name + parameters[-1], parameters[:-1]
    inside = scope.binding(*parameters)
    return scope.letting(name, parameters, expand(term, inside), sides and tuple(expand(a, inside) for a in sides))


def declared(parameters, scope):
    """The parameters with their types written out, and the scope after them."""
    found = []
    for name, own, a in parameters:
        if name in scope.bound:
            raise NotationError(f"the parameter {name} is declared twice")
        inside, written = scope, []
        for x, b in own:
            written.append(f"({x} : {shown(expand(b, inside))})")
            inside = inside.binding(x, of=expand(b, inside))
        a = expand(a, inside)
        found.append(f"({name}{''.join(written)} : {shown(a)})")
        scope = scope.binding(name, of=None if own else a)
    return found, scope


def mentions(t, name):
    return name in free(t)


def denies(t, name):
    """Whether t says somewhere that something with this name in it does not hold: (Not A), (Implies A False), (h : A) -> False."""
    if t[0] == "atom":
        return False
    if t[0] == "abs":
        return denies(t[2], name)
    if t[0] == "bind":
        return t[5] in FALSEHOODS and mentions(t[3], name) or denies(t[3], name) or denies(t[5], name)
    head, *arguments = t[1]
    denied = head == ("atom", "Not") and len(arguments) == 1 or head == ("atom", "Implies") and arguments[1:] in ([f] for f in FALSEHOODS)
    return bool(denied) and mentions(arguments[0], name) or any(denies(u, name) for u in t[1])


def illustrates(word, name, of, statement, scope):
    """[WHY] An example that does not speak of its definition, or a counterexample that denies nothing, would mislead a reader who
    trusts the word. Whether the example is a good one, no program knows."""
    if of not in scope.symbols:
        raise NotationError(f"{word} {name} of {of}: no block of this file or of a used file declares this name")
    if not mentions(statement, of):
        raise NotationError(f"{word} {name}: its statement does not mention {of}")
    if word == "Counterexample" and not denies(statement, of):
        raise NotationError(f"Counterexample {name}: its statement does not say that something about {of} is false, by Not, ≠ or -> False")


def block(r, above, scope):
    """One declaration with terms, written out; `above`: the parameters of the sections around it."""
    word, name = r.take(), r.name()
    of = r.take("of") and r.name() if word in EXAMPLES else None
    parameters, statement, body, names = r.parameters(), None, None, []
    if of or r.word() == ":":
        r.take(":")
        statement = r.expression()
    if word != "Axm":
        r.take(":=")
        body = r.expression()
    if r.word() == "where":
        while r.word() in ("where", "and"):
            r.take()
            names.append(r.definition())
    r.take(";")
    # [WHY] The names after `where` may use every parameter, so the parameters get their binders first.
    whole = scope.binding(*(x for x, _, _ in parameters))
    lets = whole
    for definition in names:
        lets = let(lets, definition)
    own, at = [], Scope(scope.bound, lets.lets, scope.types, scope.symbols)
    for parameter in parameters:
        if parameter[0] in at.bound:
            raise NotationError(f"the parameter {parameter[0]} is declared twice")
        written, after = declared([parameter], at)
        own += written
        at = Scope({**at.bound, parameter[0]: whole.bound[parameter[0]]}, lets.lets, after.types, scope.symbols)
    if statement is not None:
        statement = expand(statement, at)
    if of:
        if of in at.bound:
            raise NotationError(f"{word} {name} of {of}: {of} is a parameter here")
        illustrates(word, name, of, statement, scope)
        word = "Thm"
    written = ["Schema" if word == "Thm" and above + own else word, name, *above, *own]
    if statement is not None:
        written += [":", shown(statement)]
    if body is not None:
        written += [":=", shown(expand(body, at))]
    return " ".join(written) + " ;"


def opened(r, scope, notations):
    """open NAME t ... ; brings the names of a Notation block into the scope."""
    r.take("open")
    name, arguments = r.name(), []
    while r.word() != ";":
        arguments.append(expand(r.term(), scope))
    r.take(";")
    if name not in notations:
        raise NotationError(f"no Notation {name} above or in a used file")
    parameters, lets = notations[name]
    if len(parameters) != len(arguments):
        raise NotationError(f"open {name} takes {len(parameters)} argument(s)")
    for key, (own, term, _, sides) in lets.items():
        put = dict(zip(parameters, arguments))
        fresh = [new_name(x, free(term) | set(put).union(*map(free, arguments))) if x in put or any(x in free(u) for u in arguments) else x for x in own]
        renamed = {x: ("atom", y) for x, y in zip(own, fresh)}
        moved = lambda t: substitute(substitute(t, renamed), put)
        scope = scope.letting(key, fresh, moved(term), sides and tuple(map(moved, sides)))
    return scope


def raw_end(r):
    """Goes past a declaration that has none of the new forms."""
    long = r.word() in ("Type", "Const")
    while r.i < len(r.tokens):
        last = r.word() == "End"
        r.take()
        if r.word() == ";" and (last or not long):
            r.take()
            return
    r.fail(";")


def has_forms(r):
    """Whether the declaration has local names or is proved in steps. [WHY] Outside of a Section, `where` and `proof` may be names of
    the file; the word that begins local names stands in no parentheses, and `proof` stands first behind := and before a step."""
    k = depth = 0
    while r.word(k) not in (";", ""):
        depth += {"(": 1, ")": -1}.get(r.word(k), 0)
        if r.word(k) == "where" and not depth and r.word(k + 1) != ";" or r.word(k) == ":=" and r.word(k + 1) == "proof" and r.word(k + 2) in STEPS:
            return True
        k += 1
    return False


def declared_symbols(text):
    """The names that the blocks of a text declare: theorems, axioms, abbreviations, constants, and the symbols of the types.
    In a Type block a rule is about the first name of its left side, unless this is one of the premises, as in (f a) : (B a)."""
    found, text = set(), re.sub(r'"(?:[^"\\\n]|\\.)*"|#[^\n]*', " ", text)
    found.update(re.findall(r"^\s*(?:Axm|Schema|Thm|Example|Counterexample|abbrev(?:Type|Fm|Term|Prf))\s+([^\s():;]+)", text, re.M))
    for kind, body in re.findall(r"^\s*(Type|Const)\s(.*?)(?<!\S)End\s*;", text, re.M | re.S):
        if kind == "Const":
            typings = re.split(r"\sComputation\s", body, maxsplit=1)[0].split(";")
            found.update(words[1 if i else 0] for i, words in enumerate(map(str.split, typings)) if len(words) > 1)
        for section in re.findall(r"\b(?:Formation|Introduction|Elimination)\b(.*?)(?=\b(?:Formation|Introduction|Elimination|Computation|Uniqueness)\b|\Z)", body, re.S):
            for rule in section.split(";"):
                premises, _, left = rule.rpartition("|-")
                first = re.search(r"[^\s():;]+", left)
                if first and first[0] not in re.findall(r"\(\s*([^\s():;]+)", premises):
                    found.add(first[0])
    return found


# [WHY] Nearly all files use none of the forms; they are not read here.
USED = re.compile(r"^\s*(?:Section|Notation|Example|Counterexample)\b|\bwhere\b|:=\s*proof\b", re.M)


def written_out(text, notations, shown_path, symbols=frozenset()):
    """(the text for the type checker, the Notation blocks of the text). notations: those of the used files,
    name -> (parameters, local names). symbols: the names that the used files declare."""
    if not USED.search(re.sub(r"#[^\n]*", "", text)):
        return text, {}
    pieces, r, new, known = [], None, {}, dict(notations)
    # sections: (the parameters written out, scope) of the open ones; the last is the innermost
    sections, notation, at = [([], Scope(symbols=symbols | declared_symbols(text)))], None, 0

    def put(start, end, written):
        """The tokens from start to end become `written`, on the first line of them."""
        nonlocal at
        a, b = r.tokens[start][3], r.tokens[end - 1][4]
        pieces.extend((text[at:a], written, "\n" * text.count("\n", a, b)))
        at = b
    try:
        r = Reader(text)
        while r.i < len(r.tokens):
            start, word, (above, scope) = r.i, r.word(), sections[-1]
            inside = len(sections) > 1 or notation is not None
            if word == "Notation" and not inside:
                r.take()
                name, parameters = r.name(), r.parameters()
                if name in known:
                    raise NotationError(f"there is a Notation {name} already")
                r.take(";")
                notation = (name, [x for x, _, _ in parameters])
                sections.append(([], declared(parameters, Scope())[1]))
                written = ""
            elif word == "Section" and notation is None:
                r.take()
                own, scope = declared(r.parameters(), scope)
                r.take(";")
                sections.append((above + own, scope))
                written = ""
            elif word == "let" and inside:
                r.take()
                sections[-1] = (above, let(scope, r.definition()))
                r.take(";")
                written = ""
            elif word == "open" and inside:
                sections[-1] = (above, opened(r, scope, known))
                written = ""
            elif word == "End" and inside:
                r.take()
                r.take(";")
                sections.pop()
                if notation:
                    new[notation[0]] = known[notation[0]] = (notation[1], scope.lets)
                    notation = None
                written = ""
            elif notation is not None:
                r.fail("let, open or End")
            elif word in EXAMPLES or word in WITH_TERMS and (inside or has_forms(r)):
                written = block(r, above, scope)
            elif word in BLOCKS and not (inside and word in ("Type", "Const")):
                raw_end(r)
                continue
            else:
                r.fail("Schema, Thm, Axm, Example, Counterexample, an abbreviation, let, open, Section or End" if inside else "the first word of a declaration")
            put(start, r.i, written)
        if len(sections) > 1:
            r.fail("End ;")
    except NotationError as e:
        line = r.line() if r else 0
        raise NotationError(f"{shown_path}, " + (f"line {line}: " if r else "") + str(e)) from e
    return "".join(pieces) + text[at:], new


if __name__ == "__main__":
    from tools.theory_files import Files, UseError
    if len(sys.argv) != 2:
        sys.exit("usage: theory_notation.py FILE.obt")
    try:
        files = Files()
        print(files.texts[files.closure(sys.argv[1])[-1]])
    except UseError as error:
        sys.exit(str(error))
