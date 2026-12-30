"""What the formulas that the checker of MKTD1A prints say in a small model, for tests/test_mktd1a_checker.py. The sets of the model are the
empty set and its singleton, and every collection of sets is a class. All rules of the checker hold there and all definitions; of the
axioms those that hold are found by looking. So a theorem that is false there shows a rule of the checker that is wrong."""
import itertools
import re
import zlib

SETS = (0, 1)               # the class with the sets i, j is the number 2^i + 2^j; so the empty set is 0 and its singleton 1
CLASSES = range(4)


def parsed(text):
    """A formula as nested tuples; a bound variable is a number."""
    stack = [[]]
    for w in re.findall(r"\(|\)|[^\s()]+", text):
        if w == "(":
            stack.append([])
        elif w == ")":
            done = tuple(stack.pop())
            stack[-1].append(done)
        else:
            stack[-1].append(int(w) if w.isdigit() else w)
    (formula,), = stack
    return formula


class Model:
    def __init__(self, printed):
        """printed: the lines of the checker. A definition gives its symbol a meaning, an axiom gives none."""
        self.definitions, self.values, self.lines = {}, {}, []
        for line in printed:
            m = re.fullmatch(r"(definePred|defineClass|defineMember|axiom|theorem) (\S+) : (.*)", line)
            if m is None:
                continue
            kind, name, formula = m[1], m[2], parsed(m[3])
            self.lines.append((kind, name, formula))
            if kind.startswith("define"):
                body = formula
                while body[0] == "all":
                    body = body[1]
                # (iff (pred c ...) b), (iff (in 0 (op c ...)) b), (pred 'Eq (op c ...) b)
                head = {"definePred": body[1], "defineMember": body[1][2] if kind == "defineMember" else None, "defineClass": body[2]}[kind]
                self.definitions[head[:2]] = (kind, body[-1])

    def symbol(self, kind, name, arguments):
        key = (kind, name, arguments)
        if key not in self.values:
            if kind == "letter" or (kind, name) not in self.definitions:      # a letter, and the primitive omega: anything
                self.values[key] = zlib.crc32(str(key).encode()) % 2 == 0 if kind != "op" else 3
            else:
                how, body = self.definitions[kind, name]
                around = arguments[::-1]
                self.values[key] = self.those(body, around) if how == "defineMember" else self.value(body, around)
        return self.values[key]

    def those(self, body, around):
        """{x | body}"""
        return sum(2 ** x for x in SETS if self.value(body, (x,) + around))

    def value(self, t, around=()):
        """The truth value of a formula, the number of a class; around: the values of the variables, the innermost first."""
        if isinstance(t, int):
            return around[t]
        w, parts = t[0], t[1:]
        if w == "param":
            return self.parameters[parts[0]]
        if w in ("pred", "op", "letter"):
            return self.symbol(w, parts[0], tuple(self.value(p, around) for p in parts[1:]))
        if w in ("let", "subst"):
            return self.value(parts[1], (self.value(parts[0], around),) + around)
        if w in ("all", "some", "atMostOne", "exactlyOne", "epsClass"):
            holds = [x for x in CLASSES if self.value(parts[0], (x,) + around)]
            return {"all": len(holds) == 4, "some": len(holds) > 0, "atMostOne": len(holds) < 2, "exactlyOne": len(holds) == 1, "epsClass": min(holds, default=0)}[w]
        if w == "class":
            return self.those(parts[0], around)
        if w == "eps":
            return min((x for x in SETS if self.value(parts[0], (x,) + around)), default=0)
        if w == "the":
            holds = [x for x in CLASSES if self.value(parts[0], (x,) + around)]
            return holds[0] if len(holds) == 1 else 0
        a = [self.value(p, around) for p in parts]
        if w == "in":
            return a[0] in SETS and a[1] >> a[0] & 1 == 1
        return {"bot": lambda: False, "top": lambda: True, "not": lambda: not a[0], "implies": lambda: not a[0] or a[1], "iff": lambda: a[0] == a[1],
                "and": lambda: all(a), "or": lambda: any(a), "if": lambda: a[1] if a[0] else a[2]}[w]()

    def holds(self, formula):
        """For all values of the parameters."""
        names = sorted({int(n) for n in re.findall(r"'param', (\d+)", str(formula))})
        for values in itertools.product(CLASSES, repeat=len(names)):
            self.parameters = dict(zip(names, values))
            if not self.value(formula):
                return False
        return True
