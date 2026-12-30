#!/usr/bin/env python3
"""`by algebra` in a theory file: a proof that two terms are equal by the laws of a commutative ring or of an abelian group.

tools/theory_notation.py calls `equal` for a step `= b by algebra` of a calc and for `have h : a = b by algebra`. Both sides are
brought to one normal form: a sum of products, the summands and the factors in alphabetical order, opposite summands left out.
Each step cites a theorem of texts/common/abelian_group.obt or commutative_ring.obt, so a file that uses the words has to use these.
A term that is no sum, difference, product, 0 or 1 of the ring counts as a letter; so does c x, a number times a vector.

[WHY] The proof is written out like every other form, and the type checker reads all of it: an error here can make a proof fail,
but proves nothing false.
Terms are those of theory_notation.py. A proof is (left side, right side, term); the term None says that the sides are the same.
"""


class AlgebraError(Exception):
    """The laws do not give the equality."""


def app(head, *arguments):
    return ("app", [("atom", head), *arguments])


# head of a term -> (what it is, the number of arguments that name the structure)
RING = {"radd": "+", "rneg": "-", "rsub": "- -", "rmul": "*", "rzero": "0", "rone": "1", "rsquare": "^2"}
GROUP = {"gadd": "+", "gneg": "-", "gzero": "0"}
SIZES = {"+": 2, "- -": 2, "*": 2, "-": 1, "^2": 1, "0": 0, "1": 0}


def operation(t):
    """(the operation, the structure, the arguments) of a term, or None. The structure is ("ring", R) or ("group", G)."""
    if t[0] != "app" or t[1][0][0] != "atom":
        return None
    head, arguments = t[1][0][1], t[1][1:]
    if head == "nsub" and len(arguments) == 4:                 # x - y in a normed space
        return "- -", ("group", app("vecs", arguments[1])), arguments[2:]
    kind, sign = ("ring", RING[head]) if head in RING else ("group", GROUP.get(head))
    if not sign or len(arguments) != SIZES[sign] + 1:
        return None
    structure = arguments[0]
    if kind == "group" and structure[0] == "app" and structure[1][0] == ("atom", "additive") and len(structure[1]) == 2:
        kind, structure = "ring", structure[1][1]
    return sign, (kind, structure), arguments[1:]


class Laws:
    """The normal forms and their proofs in one ring or group."""

    def __init__(self, structure, shown, squares):
        self.structure, self.shown, self.squares = structure, shown, squares     # squares: whether (rsquare R x) is x * x here, or a letter
        kind, self.s = structure
        self.ring = kind == "ring"
        self.group = app("additive", self.s) if self.ring else self.s
        self.type = app("rel" if self.ring else "el", self.s)
        self.names = ("radd", "rneg", "rzero") if self.ring else ("gadd", "gneg", "gzero")
        self.zero = app(self.names[2], self.s)

    # ---- terms ----
    def plus(self, a, b):
        return app(self.names[0], self.s, a, b)

    def minus(self, a):
        return app(self.names[1], self.s, a)

    def times(self, a, b):
        return app("rmul", self.s, a, b)

    def product(self, factors):
        """factors: [(key, term), ...]"""
        if not factors:
            return app("rone", self.s)
        t = factors[-1][1]
        for _, u in reversed(factors[:-1]):
            t = self.times(u, t)
        return t

    def summand(self, m):
        """m: (whether it has a minus, factors)"""
        t = self.product(m[1])
        return self.minus(t) if m[0] else t

    def sum(self, summands):
        if not summands:
            return self.zero
        t = self.summand(summands[-1])
        for m in reversed(summands[:-1]):
            t = self.plus(self.summand(m), t)
        return t

    # ---- proofs ----
    def law(self, name, *terms):
        """The theorem `name` about the group, at these terms."""
        return app(name, self.group, *terms)

    def ring_law(self, name, *terms):
        return app(name, self.s, *terms)

    @staticmethod
    def same(t):
        return t, t, None

    def then(self, *proofs):
        """a = b, b = c, ... joined."""
        proofs = [p for p in proofs if p[2]] or [proofs[0]]
        left, right, result = proofs[-1]
        for a, b, p in reversed(proofs[:-1]):
            left, result = a, app("eq_trans", self.type, a, b, right, p, result)
        return left, right, result

    def back(self, proof):
        a, b, p = proof
        return b, a, p and app("eq_sym", self.type, a, b, p)

    def both(self, name, build, p, q):
        """build(a, b) = build(a', b') from a = a' and b = b'."""
        (a, a1, e), (b, b1, d) = p, q
        left, right = build(a, b), build(a1, b1)
        if e and d:
            return left, right, app(name, self.group if name == "group_add_eq" else self.s, a, a1, b, b1, e, d)
        if not e and not d:
            return self.same(left)
        hole = ("atom", "u.")                       # no name of a text; `settled` gives it one that is free
        body = build(hole, b) if e else build(a, hole)
        return left, right, app("eq_map", self.type, self.type, ("abs", ["u."], body), *((a, a1, e) if e else (b, b1, d)))

    def add(self, p, q):
        return self.both("group_add_eq", self.plus, p, q)

    def multiply(self, p, q):
        return self.both("ring_mul_eq", self.times, p, q)

    # ---- normal forms ----
    # A sum is [(minus, factors), ...] in the order of `key`, with no two opposite summands. Each function gives (sum, proof).
    @staticmethod
    def key(m):
        return len(m[1]), [k for k, _ in m[1]]

    def unfolded(self, t):
        """t with x + (-y) for x - y, and with x * x for a square, where squares are no letters.
        [WHY] By definition these are the same. Done once for the whole side and not at each difference, it leaves the type checker one
        comparison: with one at each difference it gave up on long identities."""
        found = operation(t)
        if not found or found[1] != self.structure or found[0] == "^2" and not self.squares:
            return t
        sign, _, arguments = found
        arguments = [self.unfolded(u) for u in arguments]
        if sign == "- -":
            return self.plus(arguments[0], self.minus(arguments[1]))
        if sign == "^2":
            return self.times(arguments[0], arguments[0])
        return ("app", [*t[1][:len(t[1]) - len(arguments)], *arguments])

    def normal(self, t):
        """t is unfolded"""
        found = operation(t)
        if not found or found[1] != self.structure or found[0] == "^2":
            return [(False, [(self.shown(t), t)])], self.same(t)
        sign, _, arguments = found
        if sign == "0":
            return [], self.same(self.zero)
        if sign == "1":
            return [(False, [])], self.same(app("rone", self.s))
        if sign == "-":
            a, p = self.normal(arguments[0])
            b, q = self.negated(a)
            return b, self.then(self.inside_minus(p), q)
        (a, p), (b, q) = map(self.normal, arguments)
        c, r = (self.added if sign == "+" else self.multiplied)(a, b)
        return c, self.then((self.add if sign == "+" else self.multiply)(p, q), r)

    def inside_minus(self, p):
        a, b, e = p
        return self.minus(a), self.minus(b), e and self.law("group_neg_eq", a, b, e)

    def negated(self, a):
        """-(a) as a sum"""
        whole = self.sum(a)
        if not a:
            return [], (self.minus(whole), self.zero, self.law("group_neg_zero"))
        (minus, factors), rest = a[0], a[1:]
        first = self.summand(a[0])
        turned = (not minus, factors)
        if minus:
            t = self.product(factors)
            p = self.minus(first), t, self.law("group_neg_neg", t)
        else:
            p = self.same(self.minus(first))
        if not rest:
            return [turned], p
        b, q = self.negated(rest)
        right = self.sum(rest)
        split = self.minus(whole), self.plus(self.minus(first), self.minus(right)), self.law("group_neg_add", first, right)
        return [turned, *b], self.then(split, self.add(p, q))

    def added(self, a, b):
        """a + b as one sum"""
        s, t = self.sum(a), self.sum(b)
        whole = self.plus(s, t)
        if not a:
            return b, (whole, t, self.law("gzero_left", t))
        if not b:
            return a, (whole, s, self.law("group_zero_right", s))
        if len(a) > 1:
            # (x + A) + B = x + (A + B), and x goes to its place in A + B
            x, rest = self.summand(a[0]), self.sum(a[1:])
            c, p = self.added(a[1:], b)
            d, q = self.put(a[0], c)
            return d, self.then(self.under(p, whole, self.plus, x, self.law, "gassoc", "group_put_rest", (x, rest, t)), q)
        return self.put(a[0], b)

    def put(self, m, b):
        """m + b as one sum, for one summand m"""
        x, whole = self.summand(m), self.plus(self.summand(m), self.sum(b))
        if not b:
            return [m], (whole, x, self.law("group_zero_right", x))
        y, rest = self.summand(b[0]), b[1:]
        if self.key(m) < self.key(b[0]) or self.key(m) == self.key(b[0]) and m[0] == b[0][0]:
            return [m, *b], self.same(whole)
        if self.key(m) == self.key(b[0]):
            t = self.product(m[1])
            if not rest:
                return [], (whole, self.zero, self.law("gneg_left" if m[0] else "group_neg_right", t))
            left = self.sum(rest)
            return rest, (whole, left, self.law("group_neg_add_cancel" if m[0] else "group_add_neg_cancel", t, left))
        if not rest:
            return [b[0], m], (whole, self.plus(y, x), self.law("gcomm", x, y))
        t = self.sum(rest)
        c, p = self.put(m, rest)
        q = self.under(p, whole, self.plus, y, self.law, "group_left_comm", "group_put_second", (x, y, t))
        return [b[0], *c], q if c else self.then(q, (self.plus(y, self.zero), y, self.law("group_zero_right", y)))

    @staticmethod
    def under(p, whole, build, first, law, plain, name, terms):
        """whole = build(first, c), where p says that what is left of the whole without `first` is c. By the theorem `name`, or by the law `plain`.
        [WHY] One theorem for a law and a step inside a sum: the proof names each term once, so it is about a third shorter."""
        _, c, e = p
        return whole, build(first, c), law(name, *terms, c, e) if e else law(plain, *terms)

    def multiplied(self, a, b):
        """a * b as a sum"""
        s, t = self.sum(a), self.sum(b)
        whole = self.times(s, t)
        if not a:
            return [], (whole, self.zero, self.ring_law("ring_zero_mul", t))
        if not b:
            return [], (whole, self.zero, self.ring_law("ring_mul_zero", s))
        if len(a) > 1:
            x, rest = self.summand(a[0]), self.sum(a[1:])
            (c, p), (d, q) = self.multiplied(a[:1], b), self.multiplied(a[1:], b)
            split = whole, self.plus(self.times(x, t), self.times(rest, t)), self.ring_law("ring_distrib_right", x, rest, t)
        elif len(b) > 1:
            y, rest = self.summand(b[0]), self.sum(b[1:])
            (c, p), (d, q) = self.multiplied(a, b[:1]), self.multiplied(a, b[1:])
            split = whole, self.plus(self.times(s, y), self.times(s, rest)), self.ring_law("rdistrib", s, y, rest)
        else:
            return self.summands_multiplied(a[0], b[0])
        e, r = self.added(c, d)
        return e, self.then(split, self.add(p, q), r)

    def summands_multiplied(self, m, n):
        x, y = self.product(m[1]), self.product(n[1])
        whole = self.times(self.summand(m), self.summand(n))
        factors, p = self.joined(m[1], n[1])
        minus = m[0] != n[0]
        if m[0] and n[0]:
            p = self.then((whole, self.times(x, y), self.ring_law("ring_neg_mul_neg", x, y)), p)
        elif minus:
            name = "ring_neg_mul" if m[0] else "ring_mul_neg"
            p = self.then((whole, self.minus(self.times(x, y)), self.ring_law(name, x, y)), self.inside_minus(p))
        return [(minus, factors)], p

    def joined(self, a, b):
        """The product of two products, with the factors in order"""
        s, t = self.product(a), self.product(b)
        whole = self.times(s, t)
        if not a:
            return b, (whole, t, self.ring_law("rone_left", t))
        if not b:
            return a, (whole, s, self.ring_law("ring_one_right", s))
        if len(a) == 1:
            return self.put_factor(a[0], b)
        x, rest = a[0][1], self.product(a[1:])
        c, p = self.joined(a[1:], b)
        d, q = self.put_factor(a[0], c)
        return d, self.then(self.under(p, whole, self.times, x, self.ring_law, "rmul_assoc", "ring_put_rest", (x, rest, t)), q)

    def put_factor(self, f, b):
        x, y = f[1], b[0][1]
        whole = self.times(x, self.product(b))
        if f[0] <= b[0][0]:
            return [f, *b], self.same(whole)
        if len(b) == 1:
            return [b[0], f], (whole, self.times(y, x), self.ring_law("rmul_comm", x, y))
        t = self.product(b[1:])
        c, p = self.put_factor(f, b[1:])
        return [b[0], *c], self.under(p, whole, self.times, y, self.ring_law, "ring_mul_left_comm", "ring_put_second", (x, y, t))


def settled(t, name):
    """The hole of `both` becomes this name."""
    if t[0] == "atom":
        return ("atom", name) if t[1] == "u." else t
    if t[0] == "app":
        return ("app", [settled(u, name) for u in t[1]])
    if t[0] == "abs":
        return ("abs", [name if x == "u." else x for x in t[1]], settled(t[2], name))
    return (*t[:3], settled(t[3], name), t[4], settled(t[5], name))


def equal(a, b, shown, name):
    """(the type of the sides, a proof of a = b). shown: a term as text; name: a variable that is free in neither side."""
    found = operation(a) or operation(b)
    if not found:
        raise AlgebraError(f"no side of {shown(a)} = {shown(b)} is a sum, a difference or a product")
    for squares in (False, True):
        # [WHY] A square is first tried as a letter: most identities do not need x * x, and the proof is much shorter then.
        laws = Laws(found[1], shown, squares)
        (s, p), (t, q) = laws.normal(laws.unfolded(a)), laws.normal(laws.unfolded(b))
        if [(m, [k for k, _ in f]) for m, f in s] == [(m, [k for k, _ in f]) for m, f in t]:
            break
    else:
        raise AlgebraError(f"the laws of the {laws.structure[0]} {shown(laws.s)} do not give {shown(a)} = {shown(b)}: "
                           f"the sides become {shown(laws.sum(s))} and {shown(laws.sum(t))}")
    proof = laws.then(p, laws.back(q))[2]
    return laws.type, settled(proof, name) if proof else app("refl", a)
