#!/usr/bin/env python3
"""Translates Standard ML to a theory file, with every type written.

    python3 tools/sml_to_obt.py FILE.ML ... -o FILE.obt

The files are read in this order, as one program. What is written:
- a datatype becomes a type, a function becomes a constant with one rule for each case, and no two rules fit the same arguments. A
  function without cases becomes an abbreviation. An inner `case` and an inner function become constants of their own.
- a function that may raise an exception gives an (Outcome Exn A), see program/obt/std/sml.obt. tools/sml_types.py finds which do.
- a top-level value that is computed with such functions gets some value if an exception is raised; `noExceptions` says that none is.
  A program that uses the translation has to look at it, since Standard ML would stop there.
- a function gets the content of the references that it uses (`val x = ref e`) as arguments after its own, and gives back a pair: the new content of
  those that it writes, and its result. A function value takes and gives the contents of all of them as one tuple.
- if a file defines `main`, a function from string to string, only what it needs is written, and declarations that cannot be translated are left
  out and reported.
- an array is a reference to a vector (tools/sml_vector.ML), so reading and writing one place takes as many steps as the logarithm of its length.
- int and char become Nat. So `a - b` is 0 where Standard ML gives a negative number; each `-` is reported, and a negative literal refused.
Refused, with the line: a reference that is passed on as a value, `while`, a local function with `=` or `<` that is used at two types, `val rec`, and what tools/sml_basis.ML lacks.
- a function value has the type (Fun A B) of std/sml.obt, so a list or a record can hold it. The type of a record gets a declaration of its own.
- a local function that is used for one type only gets this type. A function with `=` at any type becomes a constant of its own for each type.
- a name that is not translated, used in a function: the function raises Fail there, and this is reported. Functors are such names, and so are
  constructors that hold a reference; the cases for such a constructor are left out, because no value has it. A line `use "FILE.ML";` is skipped.

Not trusted: `./obelisk check` checks the types of the result, and a test must compare its answers with those of the original
(tests/test_sml_to_obt.py). The method: docs/want/SELF_HOSTING_PLAN.md, item 8."""
import argparse
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import sml_types as S    # noqa: E402
from tools import theory_files    # noqa: E402
from tools.sml_syntax import Node, Refused    # noqa: E402

# name -> (type, translation); {A}, {B}: the types, {0}, {1}: the arguments. A function: from the types and the texts.
PRIMITIVES = {
    "=": ("'a * 'a -> bool", "equal"), "<>": ("'a * 'a -> bool", "unequal"),
    "<": ("'a * 'a -> bool", "(lt {0} {1})"), ">": ("'a * 'a -> bool", "(lt {1} {0})"),
    "<=": ("'a * 'a -> bool", "(notb (lt {1} {0}))"), ">=": ("'a * 'a -> bool", "(notb (lt {0} {1}))"),
    "+": ("int * int -> int", "(plus {0} {1})"), "-": ("int * int -> int", "(minus {0} {1})"), "*": ("int * int -> int", "(times {0} {1})"),
    "^": ("string * string -> string", "(join {0} {1})"), "@": ("'a list * 'a list -> 'a list", "(append {A} {0} {1})"),
    "not": ("bool -> bool", "(notb {0})"), "List.length": ("'a list -> int", "(length {A} {0})"), "length": ("'a list -> int", "(length {A} {0})"),
    "size": ("string -> int", "(size {0})"), "String.size": ("string -> int", "(size {0})"), "str": ("char -> string", "(charString {0})"),
    "String.str": ("char -> string", "(charString {0})"), "Char.ofCode": ("int -> char", "{0}"), "ord": ("char -> int", "{0}"), "Char.ord": ("char -> int", "{0}"),
    "String.explode": ("string -> char list", "(codes {0})"), "explode": ("string -> char list", "(codes {0})"),
    "String.implode": ("char list -> string", "(pack {0})"), "implode": ("char list -> string", "(pack {0})"),
    # references are not values: tools/sml_types.py allows them in `val x = ref e`, `!x` and `x := e` only
    "ref": ("'a -> 'a ref", None), "!": ("'a ref -> 'a", None), ":=": ("'a ref * 'a -> unit", None),
    "Int.toString": ("int -> string", "(pack (decimal {0}))"), "IntInf.toString": ("int -> string", "(pack (decimal {0}))"),
}
USES = ["sml.obt", "decimal.obt"]
KEYWORDS = set("""Type Const Axm Thm Schema Example Counterexample abbrevTerm abbrevPrf End Computation Formation Introduction Elimination Uniqueness
and use type Section Variable let in where calc Notation by from have show assume take fn Pi Sigma discouraged checked axiom""".split())
WORD = re.compile(r'"(?:[^"\\]|\\.)*"|[\w\']+')
BINDER = re.compile(r"\((?:fn|Pi) \(([\w']+) :|\b([A-Za-z_][\w']*)\. ")
# names that the translation binds itself inside a term; `close` tells by them what is bound, so the program must not use them
DUMMIES = ["this", "that"]
CALL = re.compile(r"(\(?)\x01(\d+)\x02")


def words(text):
    return {w for w in WORD.findall(CALL.sub(" ", text)) if w[0] != '"'}


def atomic(text):
    return " " not in text or text[0] == '"' and text.count('"') == 2


# [WHY] An effect is a set: "raise", and the references that are written. What is only read needs no place in a result.
PURE, RAISE = frozenset(), frozenset(["raise"])


def written(eff):
    return sorted((v for v in eff if v != "raise"), key=lambda v: v.serial)


class Scope:
    """types: the variables that may occur, with their types; values: the text that stands for a variable of the program; state: the text
    that stands for the content of a reference now"""

    def __init__(self, types=None, values=None, state=None):
        self.types, self.values, self.state = dict(types or {}), dict(values or {}), dict(state or {})

    def copy(self):
        return Scope(self.types, self.values, self.state)


class Step:
    """kind let: x = text; split: (x, y) = text; run: x is the value of text, which has the effect eff, and y the references that it wrote.
    state: the references after the step"""

    def __init__(self, kind, x, a, text, state, y=None, b=None, eff=PURE):
        self.kind, self.x, self.a, self.text, self.state, self.y, self.b, self.eff = kind, x, a, text, dict(state), y, b, eff


class Steps(str):
    """The text of an expression that is computed in steps: an expression around it can take them over instead of nesting them."""

    def __new__(cls, text, steps, final, scope, changed, made):
        self = super().__new__(cls, text)
        self.steps, self.final, self.scope, self.changed, self.made = steps, final, scope, changed, made
        return self


class Sequence:
    """Steps one after the other. changed: references that were assigned; made: those that nobody outside knows"""

    def __init__(self, translator, scope):
        self.t, self.scope, self.steps, self.changed, self.made = translator, scope.copy(), [], set(), set()

    def absorb(self, found):
        text, eff = found
        if not isinstance(text, Steps):
            return found
        self.steps += text.steps
        self.scope.types.update(text.scope.types)
        self.scope.state = {k: text.scope.state[k] for k in self.scope.state}
        self.changed |= text.changed
        self.made |= text.made
        return text.final

    def add(self, found, a, hint="r"):
        """The value of the expression, of the type a, after a step for what it does"""
        text, eff = self.absorb(found)
        return self.run(text, eff, a, hint) if eff else text

    def run(self, text, eff, a, hint="r"):
        x, y, b, refs = self.new(hint, a), None, None, written(eff)
        if refs:
            b = self.t.state_type(refs)
            y = self.new("s", b)
            self.scope.state.update(self.t.contents(refs, y))
        self.steps.append(Step("run", x, a, text, self.scope.state, y, b, eff))
        return x

    def new(self, hint, a):
        x = self.t.fresh(hint, self.scope)
        self.scope.types[x] = a
        return x

    def name(self, text, a, hint):
        """A short text for the value, which may be used more than once"""
        if atomic(text):
            return text
        x = self.new(hint, a)
        self.steps.append(Step("let", x, a, text, self.scope.state))
        return x

    def split(self, text, a, b, hint_a, hint_b):
        x = self.new(hint_a, a)
        y = self.new(hint_b, b)
        self.steps.append(Step("split", x, a, text, self.scope.state, y, b))
        return x, y

    def done(self, found, ty):
        """The whole sequence as an expression of the type ty"""
        text, eff = self.absorb(found)
        if self.steps and not eff:
            last = self.steps[-1]
            if last.kind == "run" and last.x == text and last.state == self.scope.state and not last.eff & self.made:
                self.steps.pop()    # the value of the last step is the result
                text, eff = last.text, last.eff
        if not self.steps and not self.changed:
            return text, eff
        target = PURE.union(eff, self.changed, *(s.eff for s in self.steps)) - self.made
        return Steps(self.t.render(self.steps, (text, eff), self.scope, ty, target), self.steps, (text, eff), self.scope, self.changed, self.made), target


class Pos:
    """A place in the arguments of a rule: an argument, or a field of a constructor in it."""

    def __init__(self, ty, text=None):
        self.ty, self.text, self.hint = ty, text, None


class Row:
    def __init__(self, tests, e, binds=None, count=None):
        self.tests, self.e, self.binds, self.count = tests, e, binds or {}, count if count is not None else [0, None]


class Leaf:
    def __init__(self, state, row, literals=(), rest=()):
        self.state, self.row, self.literals, self.rest = state, row, literals, rest


class Constant:
    def __init__(self, name, types, params, result, scope, comment=""):
        """types: its type arguments; params: (name, type); rules: (variables with types, left arguments, right side)"""
        self.name, self.types, self.params, self.result, self.scope, self.comment = name, types, params, result, scope, comment
        self.rules, self.free = [], None


class ForAnyType(Exception):
    """A function takes the record type with these labels for any types of its fields"""


class Translator:
    def __init__(self, texts, uses=(), general=()):
        self.general = general    # record types that get no declaration of their own (own)
        basis = (ROOT / "tools/sml_basis.ML").read_text()
        self.inference = S.Inference(basis, PRIMITIVES)
        self.program = self.inference.run(texts)
        self.uses = uses
        self.own_types = {}    # the type of a record with its fields -> the type that is declared for it (own)
        self.constants, self.of_var, self.records, self.equalities, self.data_names, self.data = [], {}, {}, {}, {}, []
        self.warnings, self.tyscope, self.owner, self.copies, self.checks, self.globals = [], {}, "", {}, [], {}
        self.taken = set(KEYWORDS) | {"Exn", "app"} | {*DUMMIES}
        files = theory_files.Files()
        for name in USES:
            for path in files.closure(str(ROOT / "program/obt/std" / name)):
                self.taken |= declared(Path(path).read_text(encoding="utf-8"))
        self.locals = set()
        for d in self.program:
            self.collect(d)
        self.constructor_names = {}

    # ---- names ----
    def collect(self, x):
        """The names that the patterns of the program bind: a constant gets no such name if it is a value."""
        if isinstance(x, S.Var):
            if x.kind == "local":
                self.locals.add(x.name)
        elif isinstance(x, Node) and x.k != "left":
            for k, v in x.__dict__.items():
                if k in ("var", "ty"):
                    continue
                self.collect(v)
        elif isinstance(x, (list, tuple)):
            for v in x:
                self.collect(v)
        elif isinstance(x, dict):
            for v in x.values():
                self.collect(v)
        elif isinstance(x, (S.Any, S.As, S.Fits)):
            self.collect(getattr(x, "var", None) or getattr(x, "whole", None))
            self.collect(getattr(x, "subs", []))
            self.collect(getattr(x, "p", None))

    def global_name(self, name, value=False):
        if not re.match(r"[A-Za-z]", name):    # fun a == b = ...
            name = "sign" + "_".join(str(ord(c)) for c in name)
        if value and name in self.locals:
            name += "_value"
        if re.fullmatch("[A-W]", name):    # these letters stand for types (close)
            name += "_value"
        result, n = name, 1
        while result in self.taken:
            n += 1
            result = f"{name}{n}"
        self.taken.add(result)
        return result

    def fresh(self, name, scope):
        name = name or "x"
        result, n = name, 0
        while result in self.taken or result in scope.types:
            n += 1
            result = f"{name}{n}"
        return result

    def constructor(self, c):
        if c not in self.constructor_names:
            self.constructor_names[c] = self.global_name(c.name)
        return self.constructor_names[c]

    # ---- types ----
    def type(self, t):
        t = S.prune(t)
        if isinstance(t, S.TV):
            return self.tyscope.get(t, "Unit")    # a type that the program leaves open: any will do
        if isinstance(t, S.Arrow):
            eff, refs = self.effect(t.eff)
            result = self.result(self.type(t.b), eff)
            return f"(Fun {self.type(t.a)} {f'(Fun {self.state_type(refs)} {result})' if refs else result})"
        args = [self.type(a) for a in t.args]
        if t.name == "*":
            return self.product(args)
        if self.own(t):
            head, args = self.data_names[self.own(t).name], []
        elif t.name[0] == "{":
            head = self.record(t.name)
        else:
            head = {"int": "Nat", "char": "Nat", "string": "String", "bool": "Bool", "unit": "Unit", "exn": "Exn", "list": "List",
                    "option": "Option"}.get(t.name) or self.data_names[t.name]
        return f"({' '.join([head, *args])})" if args else head

    def own(self, t):
        """A record type without type variables has a declaration of its own: with a type argument for each field, (Record String (Fun ...) ...),
        it would be written out wherever the record is named. The new type, or None. If a function takes such records for any types of the fields, there
        must be one type for all of them, so `translate` begins again."""
        t = S.prune(t)
        if not isinstance(t, S.Con) or t.name[0] != "{" or t.name in self.general or len(t.args) < 3:
            return None
        if S.variables(t, []):
            raise ForAnyType(t.name)
        key = " ".join(["own", t.name, *map(self.type, t.args)])
        if key not in self.own_types:
            name = self.inference.record_names.get(t.name, "Fields")
            data = S.Data(key, [])
            S.Constructor(f"{name}_of", data, t.args, True)
            self.own_types[key] = S.Con(key)
            self.data_names[key] = self.global_name(name + "_type" if name in self.locals else name)
            self.data.append(data)
        return self.own_types[key]

    @staticmethod
    def product(args):
        return args[0] if len(args) == 1 else f"(Prod {args[0]} {Translator.product(args[1:])})"

    @staticmethod
    def effect(e):
        """(effect, the references that are read or written), from what tools/sml_types.py found"""
        found = e.solve()
        return (RAISE if "raise" in found else PURE) | {x[1] for x in found if x[0] == "w"}, sorted({x[1] for x in found if x != "raise"}, key=lambda v: v.serial)

    def result(self, ty, eff):
        """The type of a computation with the effect eff that gives a ty"""
        inner = f"(Outcome Exn {ty})" if "raise" in eff else ty
        return f"(Prod {self.state_type(written(eff))} {inner})" if written(eff) else inner

    def state_type(self, refs):
        return self.product([self.type(S.prune(v.ty).args[0]) for v in refs])

    def contents(self, refs, text):
        """the content of each reference, from the text of all of them together"""
        types = [self.type(S.prune(v.ty).args[0]) for v in refs]
        return {v: self.part(types, text, i) for i, v in enumerate(refs)}

    def state(self, refs, state):
        """all of them together, from the content of each"""
        for v in refs:
            if v not in state:
                raise Refused(f"the reference {v.name} is used where it is not known")
        return self.tuple([self.type(S.prune(v.ty).args[0]) for v in refs], [state[v] for v in refs])

    def record(self, name):
        if name not in self.records:
            labels = name.strip("{}").split(",")
            c = S.record_constructor(labels)
            self.records[name] = (self.global_name("Record_" + "_".join(labels if len(labels) < 5 else [*labels[:3], "and", str(len(labels) - 3)])), self.constructor(c), labels)
        return self.records[name][0]

    def tuple(self, types, texts):
        if not texts:
            return "star"
        if len(texts) == 1:
            return texts[0]
        return f"(pair {types[0]} {self.product(types[1:])} {texts[0]} {self.tuple(types[1:], texts[1:])})"

    def part(self, types, text, i):
        """the part i of a tuple"""
        if len(types) == 1:
            return text
        head = f"{types[0]} {self.product(types[1:])} {text}"
        return f"(fst {head})" if i == 0 else self.part(types[1:], f"(snd {head})", i - 1)

    @staticmethod
    def fields(c, ty):
        """the types of the fields of the constructor c in the type ty"""
        ty = S.prune(ty)
        new = dict(zip(c.data.params, ty.args)) if isinstance(ty, S.Con) else {}
        return [substituted(f, new) for f in c.fields]

    def built(self, c, ty, texts):
        """c applied to its fields, as a term or a pattern"""
        ty = S.prune(ty)
        if ty.name == "*":
            return self.tuple([self.type(a) for a in ty.args], texts)
        if c.name == "::" or c.name == "nil":
            name = "cons" if texts else "nil"
        elif c.data is self.inference.option:
            name = "some" if texts else "none"
        elif c.data is self.inference.bool:
            name = c.name
        else:
            self.type(ty)
            if self.own(ty):
                ty = self.own(ty)
                c = next(d for d in self.data if d.name == ty.name).constructors[0]
            name = self.constructor(c)
        parts = [name, *map(self.type, ty.args), *texts]
        return f"({' '.join(parts)})" if len(parts) > 1 else name

    # ---- constants ----
    def new(self, name, types, params, result, scope, comment=""):
        c = Constant(name, types, params, result, scope, comment)
        c.id = len(self.constants)
        self.constants.append(c)
        return c

    @staticmethod
    def call(c, args):
        head = f"\x01{c.id}\x02"
        return f"({' '.join([head, *args])})" if args else head

    # ---- expressions: each gives (text, effect); the text has the type `result` of the effect ----
    def ending(self, found, scope, ty, target):
        """The end of a computation, for one with the effect target"""
        text, eff = found
        assert "raise" not in eff - target, text    # it may write references of its own, which target lacks
        if eff == target:
            return text
        refs = written(target)
        if written(eff):
            seq = Sequence(self, scope)
            x = seq.run(text, eff, ty)
            return self.render(seq.steps, (x, PURE), seq.scope, ty, target)
        if "raise" in target and "raise" not in eff:
            text = f"(returned Exn {ty} {text})"
        return f"(pair {self.state_type(refs)} {self.result(ty, target & RAISE)} {self.state(refs, scope.state)} {text})" if refs else text

    def lift(self, found, ty, target, scope):
        """The text of a computation as one with the larger effect target"""
        text, eff = found
        if eff == target:
            return text
        if isinstance(text, Steps):
            return self.render(text.steps, text.final, text.scope, ty, target)
        return self.ending(found, scope, ty, target)

    def render(self, steps, final, scope, ty, target):
        text, whole, refs = self.ending(final, scope, ty, target), self.result(ty, target), written(target)
        for step in reversed(steps):
            if step.kind == "let":
                text = f"(letIn {step.a} {whole} {step.text} ({step.x}. {text}))"
            elif step.kind == "split":
                text = f"(caseP {step.a} {step.b} {whole} {step.text} ({step.x}. {step.y}. {text}))"
            else:
                def one(value, text, step=step):    # without the references that the step wrote
                    if "raise" not in step.eff:
                        return text
                    if not refs:
                        return f"(bindR Exn {step.a} {ty} {value} ({step.x}. {text}))"
                    e = self.fresh("e", scope)
                    failed = self.ending((f"(raised Exn {ty} {e})", RAISE), Scope(scope.types, None, step.state), ty, target)
                    return f"(caseR Exn {step.a} {whole} {value} ({step.x}. {text}) ({e}. {failed}))"
                if not step.y:
                    text = one(step.text, text)
                elif "raise" in step.eff:
                    o = self.fresh("o", scope)
                    text = f"(caseP {step.b} (Outcome Exn {step.a}) {whole} {step.text} ({step.y}. {o}. {one(o, text)}))"
                else:
                    text = f"(caseP {step.b} {step.a} {whole} {step.text} ({step.y}. {step.x}. {text}))"
        return text

    def values(self, exprs, scope, ty, then):
        """then(texts, scope) with the values of the expressions, computed from left to right; ty: the type of the result"""
        seq = Sequence(self, scope)
        texts = [seq.add(self.tr(e, seq.scope), self.type(e.ty)) for e in exprs]
        return seq.done(then(texts, seq.scope), ty)

    def let(self, hint, a, text, b, scope, then):
        """then(name) where the name stands for the text of type a; b: the type of the result. A short text is put in directly."""
        seq = Sequence(self, scope)
        return seq.done(then(seq.name(text, a, hint), seq.scope), b)

    def tr(self, e, scope):
        return getattr(self, "t_" + e.k)(e, scope)

    def t_lit(self, e, _):
        return self.literal(e.value, e.kind, e.line), PURE

    @staticmethod
    def literal(value, kind, line=0):
        if kind == "char":
            return str(ord(value))
        if kind == "number":
            if value[0] == "~":
                raise Refused(f"line {line}: a negative number")
            return value
        if all(" " <= c <= "~" and c not in '"\\' for c in value):
            return f'"{value}"'
        result = "(nil Nat)"
        for c in reversed(value):
            result = f"(cons Nat {ord(c)} {result})"
        return f"(fromCodes {result})"

    def t_typed(self, e, scope):
        return self.tr(e.e, scope)

    def t_tuple(self, e, scope):
        types = [self.type(p.ty) for p in e.parts]
        return self.values(e.parts, scope, self.type(e.ty), lambda texts, _: (self.tuple(types, texts), PURE))

    def t_record(self, e, scope):
        self.type(e.ty)
        c = S.record_constructor(sorted(e.fields))
        # the fields are computed in the order of the program
        names = list(e.fields)
        return self.values([e.fields[n] for n in names], scope, self.type(e.ty),
                           lambda texts, _: (self.built(c, e.ty, [texts[names.index(n)] for n in sorted(names)]), PURE))

    def t_if(self, e, scope):
        ty = self.type(e.ty)
        return self.values([e.c], scope, ty, lambda c, inner: self.choice(c[0], self.tr(e.a, inner), self.tr(e.b, inner), ty, inner))

    def choice(self, c, a, b, ty, scope):
        eff = a[1] | b[1]
        return f"(ite {self.result(ty, eff)} {c} {self.lift(a, ty, eff, scope)} {self.lift(b, ty, eff, scope)})", eff

    def t_andalso(self, e, scope):
        def then(c, inner):
            b = self.tr(e.b, inner)
            return self.choice(c[0], b, ("false", PURE), "Bool", inner) if b[1] else (f"(andb {c[0]} {b[0]})", PURE)
        return self.values([e.a], scope, "Bool", then)

    def t_orelse(self, e, scope):
        def then(c, inner):
            b = self.tr(e.b, inner)
            return self.choice(c[0], ("true", PURE), b, "Bool", inner) if b[1] else (f"(orb {c[0]} {b[0]})", PURE)
        return self.values([e.a], scope, "Bool", then)

    def t_raise(self, e, scope):
        ty = self.type(e.ty)
        return self.values([e.e], scope, ty, lambda x, _: (f"(raised Exn {ty} {x[0]})", RAISE))

    def t_handle(self, e, scope):
        text, eff = self.tr(e.e, scope)
        if "raise" not in eff:
            return text, eff
        ty, seq, refs = self.type(e.ty), Sequence(self, scope), written(eff)
        if refs:
            s, o = seq.new("s", self.state_type(refs)), seq.new("o", self.result(ty, RAISE))
            seq.scope.state.update(self.contents(refs, s))
        x = seq.new("x", "Exn")
        handler = self.match([(x, S.EXN)], e.rows, e.ty, seq.scope, lambda t: (f"(raised Exn {ty} {t[0]})", RAISE))
        target = handler[1].union(refs)
        if not written(target):
            return f"({'catchR' if target else 'catchV'} Exn {ty} {text} ({x}. {handler[0]}))", target
        v, whole = seq.new("v", ty), self.result(ty, target)
        answer = (f"(caseR Exn {ty} {whole} {o if refs else text} ({v}. {self.ending((v, PURE), seq.scope, ty, target)}) "
                f"({x}. {self.lift(handler, ty, target, seq.scope)}))")
        return f"(caseP {self.state_type(refs)} {self.result(ty, RAISE)} {whole} {text} ({s}. {o}. {answer}))" if refs else answer, target

    def function_text(self, ty, hint, scope, body):
        """The function of the type ty with the value body(argument, scope); a function that uses references takes their contents too"""
        ty, inner, (eff, refs) = S.prune(ty), scope.copy(), self.effect(S.prune(ty).eff)
        x = self.fresh(hint, inner)
        a = inner.types[x] = self.type(ty.a)
        inner.state, b, end = {}, self.type(ty.b), "))"
        start = f"(function {a} {self.result(b, eff)} ({x}. "
        if refs:
            state = self.state_type(refs)
            s = self.fresh("s", inner)
            inner.types[s] = state
            inner.state = self.contents(refs, s)
            start = f"(function {a} (Fun {state} {self.result(b, eff)}) ({x}. (function {state} {self.result(b, eff)} ({s}. "
            end = "))))"
        return start + self.lift(body(x, inner), b, eff, inner) + end

    def t_fn(self, e, scope):
        ty, first = S.prune(e.ty), S.bare(e.rows[0][0][0])
        return self.function_text(ty, first.var.name if isinstance(first, S.Any) and first.var else "x", scope,
                                  lambda x, inner: self.match([(x, ty.a)], e.rows, ty.b, inner)), PURE

    def t_case(self, e, scope):
        whole = e.e
        while whole.k == "typed":
            whole = whole.e
        if whole.k == "tuple" and len(whole.parts) > 1 and all(isinstance(S.bare(r[0][0]), S.Fits) or
                                                             isinstance(r[0][0], S.Any) and not r[0][0].var for r in e.rows):
            rows = [(list(S.bare(p).subs) if isinstance(p, S.Fits) else [S.Any() for _ in whole.parts], body) for (p,), body in e.rows]
            return self.values(whole.parts, scope, self.type(e.ty),
                               lambda texts, inner: self.match([(t, p.ty) for t, p in zip(texts, whole.parts)], rows, e.ty, inner))
        return self.values([e.e], scope, self.type(e.ty), lambda t, inner: self.match([(t[0], e.e.ty)], e.rows, e.ty, inner))

    def t_let(self, e, scope):
        def after(decls, scope):
            if not decls:
                return self.tr(e.e, scope)
            d, *rest = decls
            if d.k == "fun":
                self.functions(d, scope)
            elif d.k == "val":
                return self.local_value(d, e.ty, scope, lambda inner: after(rest, inner))
            elif d.k not in ("open", "type"):
                raise Refused(f"line {d.line}: a local {d.k}")
            return after(rest, scope)
        return after(e.decls, scope)

    def local_value(self, d, result, scope, then):
        """then(scope) after the declaration `val`"""
        ty, e, fits, seq = self.type(result), d.e, d.fits, Sequence(self, scope)
        if d.made:
            var, a = fits.var, self.type(d.e.x.ty)
            seq.scope.state[var] = seq.name(seq.add(self.tr(d.e.x, seq.scope), a), a, var.name)
            seq.made.add(var)
            return seq.done(then(seq.scope), ty)
        while e.k == "typed":
            e = e.e
        pairs = list(zip(fits.subs, e.parts)) if e.k == "tuple" and isinstance(fits, S.Fits) and len(e.parts) > 1 else [(fits, d.e)]
        texts, new, left = [seq.add(self.tr(part, seq.scope), self.type(part.ty)) for _, part in pairs], {}, []
        for (p, part), text in zip(pairs, texts):
            if plain(p):
                self.bind(seq, p, text, part.ty, new)
            else:
                left.append((p, text, part.ty))
        seq.scope.values.update(new)

        def rest(i, inner):
            if i == len(left):
                return then(inner)
            p, text, t = left[i]
            return self.match([(text, t)], [([p], lambda there: rest(i + 1, there))], result, inner)
        return seq.done(rest(0, seq.scope), ty)

    def bind(self, seq, p, text, ty, new):
        """Steps that take the value apart by a pattern of names and tuples; new: the names of the program with their texts"""
        if isinstance(p, S.As):
            text = new[p.var] = seq.name(text, self.type(ty), p.var.name)
            self.bind(seq, p.p, text, ty, new)
        elif isinstance(p, S.Any):
            if p.var:
                new[p.var] = seq.name(text, self.type(ty), p.var.name)
        else:
            types, subs = [self.type(t) for t in S.prune(ty).args], p.subs
            for i, q in enumerate(subs[:-1]):
                last = i == len(subs) - 2
                x, text = seq.split(text, types[i], self.product(types[i + 1:]), hint(q), hint(subs[-1]) if last else "p")
                self.bind(seq, q, x, S.prune(ty).args[i], new)
            self.bind(seq, subs[-1], text, S.prune(ty).args[-1], new)

    # ---- application ----
    def t_name(self, e, scope):
        v = e.var
        if v in scope.values:
            return scope.values[v], PURE
        if isinstance(v, S.Var) and v.kind in ("local", "val"):
            return self.call(self.constant(v), self.type_arguments(e)), PURE
        if isinstance(v, S.Constructor) and not v.carries:
            return self.built(v, e.ty, []), PURE
        return self.function_value(e, e.ty, [], scope), PURE

    def constant(self, v):
        if v not in self.of_var:
            raise Refused(f"{v.name} is left out")
        return self.of_var[v]

    def type_arguments(self, e):
        return [self.type(t) for t in (e.inst if len(e.inst) == len(e.var.vars) else e.var.vars)]

    def signature(self, e):
        """For a name of a function: (for each argument the number of its parts or None, what gives the call from all parts, whether that may raise)"""
        v = e.var
        if e.k == "select":
            record = S.prune(e.ty).a
            return [None], lambda x, scope: self.selected(record, e.label, x[0]), PURE
        if isinstance(v, S.Constructor):
            n = len(v.fields)
            ty = S.prune(e.ty).b
            return [n if n > 1 else None], lambda x, scope: self.built(v, ty, x), PURE
        ty, groups = v.ty, []
        for _ in range(v.arity if v.kind == "fun" else 1):
            ty = S.prune(ty)
            groups.append(parts_of(ty.a))
            ty = ty.b
        if v.kind == "prim":
            return groups, lambda x, scope: self.primitive(e, x, scope), PURE
        types = self.type_arguments(e)
        constant = self.basis_function(v) if v.basis else self.constant(v)
        eff, refs = self.effect(v.eff)

        def give(x, scope):
            self.state(refs, scope.state)
            return self.call(constant, types + x + [scope.state[r] for r in refs])
        return groups, give, eff

    def split(self, text, ty, n):
        """the texts of the parts of an argument that is given as separate arguments"""
        if n is None:
            return [text]
        types = [self.type(t) for t in S.prune(ty).args]
        return [self.part(types, text, i) for i in range(n)]

    def function_value(self, e, ty, done, scope):
        """The function e as a value of the type ty, after the argument texts `done`"""
        groups, give, eff = self.signature(e)

        def more(ty, i, done, scope):
            if i == len(groups):
                return give(done, scope), eff
            ty = S.prune(ty)
            return self.function_text(ty, "x", scope, lambda x, inner: more(ty.b, i + 1, done + self.split(x, ty.a, groups[i]), inner)), PURE
        n = 0
        while n < len(groups) and done and sum(1 if g is None else g for g in groups[:n]) < len(done):
            n += 1
        return more(ty, n, done, scope)[0]

    def t_select(self, e, scope):
        e.var = None
        return self.function_value(e, e.ty, [], scope), PURE

    def t_app(self, e, scope):
        head, args = e, []
        while head.k == "app":
            args.insert(0, head)
            head = head.f
        result, seq = self.type(e.ty), Sequence(self, scope)
        if head.k == "name" and head.name in ("!", ":=") and not hasattr(head, "var"):    # sml_types.py gives them no variable
            ref = args[0].x if head.name == "!" else args[0].x.parts[0]
            self.state([ref.var], scope.state)
            if head.name == "!":
                return scope.state[ref.var], PURE
            new = args[0].x.parts[1]
            seq.scope.state[ref.var] = seq.name(seq.add(self.tr(new, seq.scope), self.type(new.ty)), self.type(new.ty), ref.var.name)
            seq.changed.add(ref.var)
            return seq.done(("star", PURE), result)
        if head.k == "fn":    # (fn p => e) x is a `case`
            first = args[0]
            text = seq.add(self.tr(first.x, seq.scope), self.type(first.x.ty))
            found = self.match([(text, first.x.ty)], head.rows, first.ty, seq.scope)
            return seq.done(self.applied(found, first.ty, args[1:], seq.scope), result)
        if head.k == "select":
            head.var = None
        elif head.k != "name" or head.var in scope.values or isinstance(head.var, S.Var) and head.var.kind in ("local", "val"):
            return self.applied(self.tr(head, scope), head.ty, args, scope)
        groups, give, eff = self.signature(head)
        now, done, whole = args[:len(groups)], [], len(args) >= len(groups)
        for app, n in zip(now, groups):
            x = app.x
            while x.k == "typed":
                x = x.e
            for part in x.parts if n is not None and x.k == "tuple" else [app.x]:
                a = self.type(part.ty)
                text = seq.add(self.tr(part, seq.scope), a)
                # an argument that is taken apart, or that waits in a function for the next one, is computed once
                done += self.split(seq.name(text, a, "p"), part.ty, n) if part is app.x and n is not None else [text if whole else seq.name(text, a, "x")]
        if whole:
            return seq.done(self.applied((give(done, seq.scope), eff), now[-1].ty, args[len(groups):], seq.scope), result)
        return seq.done((self.function_value(head, now[-1].ty, done, seq.scope), PURE), result)

    def applied(self, found, ty, apps, scope):
        """a function value applied to the arguments of the applications `apps`, one after the other"""
        if not apps:
            return found
        seq = Sequence(self, scope)
        for app in apps:
            f = seq.add(found, self.type(ty), "f")
            x = seq.add(self.tr(app.x, seq.scope), self.type(app.x.ty))
            eff, refs = self.effect(S.prune(ty).eff)
            a, b = self.type(app.x.ty), self.result(self.type(app.ty), eff)
            if refs:
                state = self.state_type(refs)
                found = f"(apply {state} {b} (apply {a} (Fun {state} {b}) {f} {x}) {self.state(refs, seq.scope.state)})", eff
            else:
                found = f"(apply {a} {b} {f} {x})", eff
            ty = app.ty
        return seq.done(found, self.type(ty))

    def primitive(self, e, x, scope):
        given = PRIMITIVES[e.var.name][1]
        types = [S.prune(t) for t in e.inst]
        if given in ("equal", "unequal"):
            text = self.equality(types[0], e.line)(*x)
            return text if given == "equal" else f"(notb {text})"
        if e.var.name in S.ORDER and not (isinstance(types[0], S.Con) and types[0].name in ("int", "char")):
            raise Refused(f"line {e.line}: {e.var.name} at the type {S.shown(types[0])}")
        if e.var.name == "-":
            self.warnings.append(f"line {e.line}: a - b is 0 if b > a")
        if "decimal" in given:
            self.uses = [*self.uses, "decimal.obt"]
        return given.format(*x, **{n: self.type(t) for n, t in zip("AB", types)})

    def basis_function(self, v):
        """The constant for a copy of a function of the Basis; copies whose functions raise at the same places share it."""
        raised = []

        def flags(t):
            t = S.prune(t)
            if isinstance(t, S.Arrow):
                raised.append(t.eff.solve())
            for p in S.parts(t):
                flags(p)
        flags(v.ty)
        key = (v.basis if v.basis.home else v.basis.name, tuple(raised), v.eff.solve(), self.type(v.ty) if v.basis.home else "")
        if key not in self.copies:
            structure, _, name = v.basis.name.rpartition(".")
            old, self.tyscope, self.owner, owner = self.tyscope, {}, name, self.owner
            name = name if structure in ("List", "") else structure[0].lower() + structure[1:] + name[0].upper() + name[1:]
            self.copies[key] = self.function(v.decl, Scope(), name + ("Raising" if any(raised) and v.basis.name not in ("List.hd", "List.tl") else ""))
            self.body(v.decl, self.copies[key], Scope())
            self.tyscope, self.owner = old, owner
        return self.copies[key]

    def selected(self, record, label, text):
        record = S.prune(record)
        if record.name == "*":
            return self.part([self.type(a) for a in record.args], text, int(label) - 1)
        labels, own = record.name.strip("{}").split(","), self.own(record)
        letters = [] if own else [chr(65 + i) for i in range(len(labels))]
        ty = own or S.Con(record.name, S.record_constructor(labels).data.params)
        key = (ty.name, label)
        if key not in self.copies:
            old, self.tyscope = self.tyscope, {} if own else dict(zip(ty.args, letters))
            types = [self.type(t) for t in (record.args if own else ty.args)]
            const = self.copies[key] = self.new(self.global_name(f"{label}_of_{self.type(ty).strip('(').split()[0]}"), letters, [("r", self.type(ty))],
                                                types[labels.index(label)], Scope())
            fields = [(self.fresh(n, Scope()), t) for n, t in zip(labels, types)]
            const.rules = [(fields, [self.built(S.record_constructor(labels), record if own else ty, [n for n, _ in fields])], fields[labels.index(label)][0])]
            self.tyscope = old
        return self.call(self.copies[key], [self.type(a) for a in ([] if own else record.args)] + [text])

    # ---- equality ----
    def equality(self, ty, line):
        """from two texts of the type ty the text that says whether they are equal"""
        ty = S.prune(ty)
        if isinstance(ty, S.Arrow) or isinstance(ty, S.TV) and ty not in getattr(self, "eq_scope", {}):
            raise Refused(f"line {line}: = at the type {S.shown(ty)}")
        if isinstance(ty, S.TV):
            return lambda a, b: f"({self.eq_scope[ty]} {a} {b})"
        simple = {"int": "eqNat", "char": "eqNat", "string": "eqString", "bool": "eqBool"}.get(ty.name)
        if simple:
            return lambda a, b: f"({simple} {a} {b})"
        if ty.name == "unit":
            return lambda a, b: "true"
        ty = self.own(ty) or ty
        types = [self.type(a) for a in ty.args]
        inner = [f"(this. that. {self.equality(a, line)('this', 'that')})" for a in ty.args]
        if ty.name == "*":
            def tupled(types, inner):
                if len(types) == 2:
                    return f"(eqProd {' '.join(types + inner)}"
                return f"(eqProd {types[0]} {self.product(types[1:])} {inner[0]} (this. that. {tupled(types[1:], inner[1:])} this that))"
            return lambda a, b: f"{tupled(types, inner)} {a} {b})"
        if ty.name in ("list", "option"):
            head = "eqList" if ty.name == "list" else "eqOption"
            return lambda a, b: f"({head} {types[0]} {inner[0]} {a} {b})"
        const = self.equality_of(ty)
        return lambda a, b: self.call(const, types + inner + [a, b])

    def equality_of(self, ty):
        if ty.name in self.equalities:
            return self.equalities[ty.name]
        name = self.type(ty).strip("(").split()[0].rstrip(")")
        data = next((d for d in self.data if d.name == ty.name), None) or S.record_constructor(ty.name.strip("{}").split(",")).data
        old = self.tyscope, getattr(self, "eq_scope", {})
        letters = [chr(65 + i) for i in range(len(data.params))]
        self.tyscope = dict(zip(data.params, letters))
        self.eq_scope = {p: "eq" + a for p, a in self.tyscope.items()}
        whole = S.Con(ty.name, data.params)
        text = self.type(whole)
        compare = [("eq" + a, f"((x : {a}) (y : {a}) : Bool)") for a in letters]
        const = self.equalities[ty.name] = self.new(self.global_name("eq_" + name), letters, compare + [("a", text), ("b", text)], "Bool", Scope())
        for c in data.constructors:
            for d in data.constructors:
                left = [(f"a{i + 1}", self.type(f)) for i, f in enumerate(c.fields)]
                right = [(f"b{i + 1}", self.type(f)) for i, f in enumerate(d.fields)]
                result = "true" if c is d else "false"
                if c is d and left:
                    tests = [self.equality(f, 0)(a, b) for f, (a, _), (b, _) in zip(c.fields, left, right)]
                    result = tests[-1]
                    for test in reversed(tests[:-1]):
                        result = f"(andb {test} {result})"
                const.rules.append((compare + left + right, [n for n, _ in compare] + [self.built(c, whole, [a for a, _ in left]), self.built(d, whole, [b for b, _ in right])], result))
        self.tyscope, self.eq_scope = old
        return const

    # ---- patterns ----
    def constructors(self, ty):
        ty = S.prune(ty)
        inference = self.inference
        if ty.name == "*":
            return [S.PRODUCTS[len(ty.args)]]
        if ty.name[0] == "{":
            return [S.record_constructor(ty.name.strip("{}").split(","))]
        return {"bool": inference.bool, "list": inference.list, "option": inference.option}.get(ty.name, None) and \
            {"bool": inference.bool, "list": inference.list, "option": inference.option}[ty.name].constructors or \
            (self.exceptions if ty.name == "exn" else next(d for d in self.data if d.name == ty.name).constructors)

    def normal(self, row, state):
        """The row with the tests that are left in this state, or None if it does not fit."""
        tests, binds, todo = [], dict(row.binds), list(row.tests)
        while todo:
            pos, p = todo.pop(0)
            while isinstance(p, S.As):
                binds[p.var] = pos
                pos.hint = pos.hint or p.var.name
                p = p.p
            if isinstance(p, S.Any):
                if p.var:
                    binds[p.var] = pos
                    pos.hint = pos.hint or p.var.name
            elif isinstance(p, S.Fits) and pos in state:
                c, subs = state[pos]
                if c is not p.c:
                    return None
                if p.whole:
                    whole = Pos(S.Con("*", [s.ty for s in subs]))
                    state[whole] = (S.PRODUCTS[len(subs)], subs)
                    binds[p.whole] = whole
                todo = list(zip(subs, p.subs)) + todo
            else:
                tests.append((pos, p))
        return Row(tests, row.e, binds, row.count)

    def leaves(self, state, rows, merge):
        """The cases, each with the row that decides it. merge: a `case` about a variable of the rule is split in the same constant."""
        rows = [r for r in (self.normal(r, state) for r in rows) if r]
        if not rows:
            return [Leaf(state, None)]
        first = rows[0]
        pos = next((pos for pos, p in first.tests if isinstance(p, S.Fits)), None)
        if pos is None:
            if first.tests:
                first.count[0] += 1
                return [Leaf(state, first, first.tests, rows[1:])]
            e = first.e
            while isinstance(e, Node) and e.k == "typed":
                e = e.e
            if merge and isinstance(e, Node) and e.k == "case":
                names = e.e.parts if e.e.k == "tuple" and len(e.e.parts) > 1 else [e.e]
                fits = [S.bare(r[0][0]) for r in e.rows]
                flat = names is not getattr(e.e, "parts", None) or all(isinstance(p, S.Fits) or isinstance(p, S.Any) and not p.var for p in fits)
                if flat and all(n.k == "name" and n.var in first.binds for n in names):
                    inner = []
                    for (p,), body in e.rows:
                        subs = [p] if len(names) == 1 else S.bare(p).subs if isinstance(p, S.Fits) else [S.Any()] * len(names)
                        inner.append(Row([(first.binds[n.var], q) for n, q in zip(names, subs)], body, dict(first.binds)))
                    return self.leaves(state, inner, merge)
            first.count[0] += 1
            return [Leaf(state, first)]
        found = []
        for c in self.constructors(pos.ty):
            subs = [Pos(t) for t in self.fields(c, pos.ty)]
            found += self.leaves({**state, pos: (c, subs)}, rows, merge)
        return found

    def shown(self, pos, state, scope, bound):
        """The text of a place; a place without constructor gets a name, which is added to bound."""
        if pos.text is not None:
            return pos.text
        if pos in state:
            c, subs = state[pos]
            return self.built(c, pos.ty, [self.shown(s, state, scope, bound) for s in subs])
        if pos not in bound:
            name = self.fresh(pos.hint or default_name(pos.ty), scope)
            bound[pos] = name
            scope.types[name] = self.type(pos.ty)
        return bound[pos]

    def right_side(self, leaf, scope, bound, ty, fail):
        """(text, whether it may raise) for a leaf"""
        if leaf.row is None:
            return fail
        row, inner = leaf.row, scope.copy()
        texts = {v: self.shown(p, leaf.state, scope, bound) for v, p in row.binds.items()}
        inner.types.update(scope.types)
        literals = [(self.shown(pos, leaf.state, scope, bound), p) for pos, p in leaf.literals]
        inner.types.update(scope.types)
        if row.count[0] > 1 and not small(row.e):
            if row.count[1] is None:    # a constant for the right side that several rules share
                there, names = (scope.outer if hasattr(scope, "outer") else scope).copy(), []
                for v in texts:
                    name = self.fresh(v.name, there)
                    there.types[name] = self.type(v.ty)
                    there.values[v] = name
                    names.append((name, self.type(v.ty)))
                const = self.new(self.global_name(self.owner + "_else"), [], names, None, there)
                body, eff = self.do(row.e, there)
                const.result = self.result(self.type(ty), eff)
                const.rules = [(names, [n for n, _ in names], body)]
                row.count[1] = (const, eff, list(texts))
            const, eff, order = row.count[1]
            found = self.call(const, [texts[v] for v in order]), eff
        else:
            inner.values.update(texts)
            found = self.do(row.e, inner)
        if literals:
            tests = [f"({'eqString' if p.ty is S.STRING else 'eqNat'} {t} {self.literal(p.value, {'string': 'string', 'char': 'char'}.get(p.ty.name, 'number'))})"
                     for t, p in literals]
            test = tests[-1]
            for t in reversed(tests[:-1]):
                test = f"(andb {t} {test})"
            found = self.choice(test, found, self.rest(leaf, scope, bound, ty, fail), self.type(ty), scope)
        return found

    def do(self, e, scope):
        return e(scope) if callable(e) else self.tr(e, scope)

    def rest(self, leaf, scope, bound, ty, fail):
        """The rows after one that tests a number or a text: in place if they need no more cases, else by a constant."""
        rows = []
        for r in leaf.rest:
            rows.append(r)
            if not r.tests:
                break
        if not rows:
            return fail
        if any(isinstance(p, S.Fits) for r in rows for _, p in r.tests):
            places = list(dict.fromkeys(pos for r in rows for pos, _ in r.tests))
            inner = scope.copy()
            args, new = [], []
            for pos in places:
                args.append((self.shown(pos, leaf.state, scope, bound), pos.ty))
            for r in rows:
                tests = dict(r.tests)
                binds = {v: self.shown(p, leaf.state, scope, bound) for v, p in r.binds.items()}

                def body(there, e=r.e, binds=binds):
                    there = there.copy()
                    there.values = {**binds, **there.values}
                    return self.do(e, there)
                new.append(([tests.get(pos, S.Any()) for pos in places], body))
            inner.types.update(scope.types)
            return self.match(args, new, ty, inner, lambda _: fail)
        return self.right_side(Leaf(leaf.state, Row([], rows[0].e, rows[0].binds, rows[0].count), rows[0].tests, rows[1:]), scope, bound, ty, fail)

    def match(self, args, rows, ty, scope, fail=None):
        """`case` of the arguments (text, type) with rows (patterns, expression); fail: from the texts the result without a fitting row"""
        fail = fail or (lambda _: self.no_match(ty))
        if all(plain(p) for p in rows[0][0]):    # the first row fits
            seq, new = Sequence(self, scope), {}
            for (text, t), p in zip(args, rows[0][0]):
                self.bind(seq, p, text, t, new)
            seq.scope.values.update(new)
            return seq.done(self.do(rows[0][1], seq.scope), self.type(ty))
        roots = [Pos(t) for _, t in args]
        made = [Row(list(zip(roots, patterns)), e) for patterns, e in rows]
        leaves = self.leaves({}, made, False)
        if len(leaves) == 1 and not leaves[0].state:    # no cases: the arguments are put in directly, or named once
            def named(i, scope):
                if i == len(args):
                    return self.right_side(leaves[0], scope, {}, ty, fail([r.text for r in roots]))
                used = leaves[0].row and (roots[i] in leaves[0].row.binds.values() or any(p is roots[i] for p, _ in leaves[0].literals)) \
                    or any(p is roots[i] for r in leaves[0].rest for p in [q for q, _ in r.tests] + list(r.binds.values()))
                if not used:
                    roots[i].text = args[i][0]
                    return named(i + 1, scope)

                def then(x, inner):
                    roots[i].text = x
                    return named(i + 1, inner)
                return self.let(roots[i].hint, self.type(args[i][1]), args[i][0], self.type(ty), scope, then)
            return named(0, scope)
        outer, params = scope.copy(), []
        for pos in roots:
            name = self.fresh(pos.hint or default_name(pos.ty), outer)
            outer.types[name] = self.type(pos.ty)
            params.append((name, self.type(pos.ty)))
        const = self.new(self.global_name(self.owner + "_case"), [], params, None, scope)
        eff = self.rules(const, roots, leaves, ty, scope, fail)
        return self.call(const, [t for t, _ in args]), eff

    def no_match(self, ty):
        return f"(raised Exn {self.type(ty)} {self.constructor(self.inference.match)})", RAISE

    def rules(self, const, roots, leaves, ty, scope, fail, eff=None, refs=()):
        """The rules of a constant, one for each leaf. eff: known for a function, else found here; refs: the arguments for references"""
        found = []
        for leaf in leaves:
            inner, bound = scope.copy(), {}
            inner.outer = scope
            left = [self.shown(p, leaf.state, inner, bound) for p in roots]
            failed = fail(left) if leaf.row is None or leaf.literals else None
            found.append((bound, left, self.right_side(leaf, inner, bound, ty, failed), inner))
        eff = PURE.union(*(right[1] for _, _, right, _ in found)) if eff is None else eff
        for bound, left, right, inner in found:
            const.rules.append(([(n, self.type(p.ty)) for p, n in bound.items()] + list(refs), left + [n for n, _ in refs],
                                self.lift(right, self.type(ty), eff, inner)))
        const.result = self.result(self.type(ty), eff)
        return eff

    # ---- declarations ----
    def function(self, f, scope, name, comment=""):
        letters = iter("ABCDEFGHIJKLMNOPQRSTUVW")
        types = []
        for v in f.var.vars:
            letter = next(a for a in letters if a not in self.tyscope.values() and a not in self.taken)
            self.tyscope[v] = letter
            types.append(letter)
        const = self.of_var[f.var] = self.new(self.global_name(name), types, None, None, scope, comment)
        return const

    def body(self, f, const, scope):
        roots, state, places = [], {}, []
        for a in f.args:
            root, n = Pos(a), parts_of(a)
            places.append(root)
            if n is None:
                roots.append(root)
            else:
                state[root] = (S.PRODUCTS[n] if n else None, [Pos(t) for t in S.prune(a).args])
                roots += state[root][1]
        rows = [Row([(p, q) for p, q in zip(places, patterns) if p not in state or state[p][0]], e) for patterns, e in f.rows]
        leaves = self.leaves(state, rows, True)
        scope, (eff, used), refs = scope.copy(), self.effect(f.eff), []
        scope.state = {}
        for v in used:
            name = scope.state[v] = self.fresh(v.name, scope)
            scope.types[name] = self.type(S.prune(v.ty).args[0])
            refs.append((name, scope.types[name]))
        names = scope.copy()
        const.params = []
        for pos in roots:
            name = self.fresh(pos.hint or default_name(pos.ty), names)
            names.types[name] = self.type(pos.ty)
            const.params.append((name, self.type(pos.ty)))
        const.params += refs
        self.rules(const, roots, leaves, f.result, scope, lambda _: self.no_match(f.result), eff, refs)

    def functions(self, d, scope):
        outer = self.owner
        made = [self.function(f, scope, f"{outer}_{f.name}" if outer else f.name, d.comment if i == 0 else "") for i, f in enumerate(d.functions)]
        for f, const in zip(d.functions, made):
            self.owner = const.name
            self.body(f, const, scope)
        self.owner = outer

    def declaration(self, d):
        if d.k == "structure":
            for e in d.decls or []:
                self.declaration(e)
        elif d.k == "local":
            for e in d.hidden + d.shown:
                self.declaration(e)
        elif d.k in ("fun", "val"):
            self.tyscope = {}
            tables = ("of_var", "copies", "equalities", "globals", "checks", "constants")
            before = {name: getattr(self, name).copy() for name in tables}
            try:
                self.functions(d, Scope()) if d.k == "fun" else self.value(d)
            except Refused as refused:
                if not self.inference.partial:
                    raise
                self.__dict__.update(before)
                self.owner = ""
                self.inference.left.append(f"line {d.line}: {', '.join(f.name for f in d.functions) if d.k == 'fun' else 'val'}: {refused}")

    def value(self, d):
        e, p = d.e, d.fits
        if d.made:
            const = self.new(self.global_name(p.var.name + "_start"), [], [], None, Scope(), d.comment)
            self.computed(const, self.tr(e.x, Scope(None, None, self.globals)), e.x.ty, d.line)
            self.globals[p.var] = self.call(const, [])
            return
        while e.k == "typed":
            e = e.e
        if e.k == "tuple" and isinstance(p, S.Fits):
            pairs = list(zip(p.subs, e.parts))
        else:
            pairs = [(p, d.e)]
        for i, (p, part) in enumerate(pairs):
            # `val _ = e` counts for the references that e writes
            name = "value" if isinstance(p, S.Fits) or not p.var else p.var.name
            types = []
            for v in p.var.vars if isinstance(p, S.Any) and p.var else []:
                self.tyscope[v] = chr(65 + len(types))
                types.append(self.tyscope[v])
            const = self.new(self.global_name(name, True), types, [], None, Scope(), d.comment if i == 0 else "")
            self.owner = const.name
            self.computed(const, self.tr(part, Scope(None, None, self.globals)), part.ty, d.line)
            if isinstance(p, S.Any):
                if p.var:
                    self.of_var[p.var] = const
                continue
            found = []
            self.bound_in(p, found)
            for v in found:
                there = self.of_var[v] = self.new(self.global_name(v.name, True), [], [], None, Scope())
                self.owner = there.name
                self.computed(there, self.match([(self.call(const, []), part.ty)], [([p], lambda s, v=v: (s.values[v], PURE))], v.ty, Scope()),
                              v.ty, d.line)
        self.owner = ""

    def computed(self, const, found, ty, line):
        """Gives the constant of a top-level value its value; if that may raise, also a constant for the outcome."""
        (text, eff), shown = found, self.type(ty)
        if eff:
            outcome = self.new(self.global_name(const.name + "_outcome"), [], [], self.result(shown, eff), Scope())
            outcome.rules = [([], [], text)]
            text, refs = self.call(outcome, []), written(eff)
            if refs:
                parts = f"{self.state_type(refs)} {self.result(shown, eff & RAISE)} {text}"
                self.globals.update(self.contents(refs, f"(fst {parts})"))
                text = f"(snd {parts})"
            if "raise" in eff:
                self.checks.append((outcome, f"(isReturned Exn {shown} {text})"))
                text = f"(okOr Exn {shown} {text} {self.default(ty, line)})"
        const.result, const.rules = shown, [([], [], text)]

    def bound_in(self, p, found):
        if getattr(p, "var", None):
            found.append(p.var)
        if getattr(p, "whole", None):
            found.append(p.whole)
        for q in getattr(p, "subs", []) + ([p.p] if isinstance(p, S.As) else []):
            self.bound_in(q, found)

    def default(self, ty, line, seen=()):
        """An element of the type. [WHY] A constant without a rule for exceptions would be an element of any type at all, so
        of the empty one too. The value is used only if `noExceptions` is false."""
        ty = S.prune(ty)
        if isinstance(ty, S.Con):
            simple = {"int": "0", "char": "0", "string": '""', "unit": "star"}.get(ty.name)
            if simple:
                return simple
            for c in sorted(self.constructors(ty), key=lambda c: len(c.fields)) if ty.name not in seen else []:
                try:
                    return self.built(c, ty, [self.default(f, line, (*seen, ty.name)) for f in self.fields(c, ty)])
                except Refused:
                    pass
        raise Refused(f"line {line}: no element of the type {S.shown(ty)} is known for the case of an exception")

    def types_of(self, decls):
        for d in decls:
            if d.k == "datatype":
                if len({tuple(p.name for p in data.params) for data in d.data}) > 1:
                    raise Refused(f"line {d.line}: types that use each other, with different parameters")
                for data in d.data:
                    self.data_names[data.name] = self.global_name(data.name)
                    self.data.append(data)
            elif d.k == "structure":
                self.types_of(d.decls or [])
            elif d.k == "local":
                self.types_of(d.hidden + d.shown)
            elif d.k == "let":
                raise Refused(f"line {d.line}: a local type")

    # ---- the file ----
    def close(self):
        """Gives each constant the variables of the places around it that its rules use, also through other constants."""
        for c in self.constants:
            texts = [c.result, *(t for _, t in c.params)] + [x for bound, left, right in c.rules for x in [right, *left, *(t for _, t in bound)]]
            c.calls = {int(n) for t in texts for _, n in CALL.findall(t)}
            texts = [re.sub(r'"[^"]*"', '""', t) for t in texts]
            c.words = set().union(*map(words, texts))
            c.bound = {n for n, _ in c.params} | {n for b, _, _ in c.rules for n, _ in b} | set(c.types) | \
                {n for t in texts for m in BINDER.findall(t) for n in m if n}
            c.near = {n: t for n, t in c.scope.types.items()}
            c.free = set()
        letters = set("ABCDEFGHIJKLMNOPQRSTUVW") - self.taken
        changed = True
        while changed:
            changed = False
            for c in self.constants:
                free = {w for w in c.words if w in c.near or w in letters}
                for n in c.calls:
                    free |= self.constants[n].free
                free -= c.bound
                for w in list(free):
                    free |= words(c.near.get(w, "")) & letters - c.bound
                if free != c.free:
                    c.free, changed = free, True
        for c in self.constants:
            c.extra = [(a, "type") for a in sorted(c.free - set(c.near))] + [(n, t) for n, t in c.near.items() if n in c.free]

    def linked(self, text):
        def one(m):
            c = self.constants[int(m[2])]
            head = " ".join([c.name, *(n for n, _ in c.extra)])
            return "(" + head if m[1] else f"({head})" if c.extra else head
        # a call without arguments of its own is never preceded by its own parenthesis
        return CALL.sub(one, text)

    def components(self):
        """The constants in an order where each comes after those that it calls; those that call each other together."""
        return [[self.constants[n] for n in group] for group in in_order({c.id: c.calls for c in self.constants})]

    def run(self, header=""):
        self.types_of(self.program)
        self.exceptions = [c for c in self.inference.exn.constructors if c.name not in BASIS_EXCEPTIONS or c in self.used_exceptions()]
        for d in self.program:
            self.declaration(d)
        main = next((c for c in self.constants if c.name == "main"), None)
        if self.inference.partial:
            if not main:
                raise Refused(next(x for x in reversed(self.inference.left) if re.search(r"\bmain\b", x)))
            main = self.starting(main)
        self.close()
        needed, todo = set(), [main.id] if main else [c.id for c in self.constants]
        while todo:
            n = todo.pop()
            if n not in needed:
                needed.add(n)
                todo += self.constants[n].calls
        checks = [text for outcome, text in self.checks if outcome.id in needed]
        if checks:
            const = self.new(self.global_name("noExceptions"), [], [], "Bool", Scope(), "whether every value above was computed without an exception")
            text = checks[-1]
            for c in reversed(checks[:-1]):
                text = f"(andb {c} {text})"
            const.rules = [([], [], text)]
            needed.add(const.id)
            self.close()
        body = [self.group_block(g) for g in self.components() if g[0].id in needed]
        exn = S.Data("exn", [], "the exceptions of the program")
        exn.constructors = self.exceptions
        types = {self.data_names[d.name]: d for d in self.data} | {"Exn": exn} | {name: S.record_constructor(labels).data for name, _, labels in self.records.values()}
        calls = {name: words(re.sub("#.*", "", self.data_block([(name, d)]))) & set(types) for name, d in types.items()}
        todo, needed = list(words("\n".join(re.sub("#.*", "", b) for b in body)) & set(types)), set()
        while todo:
            n = todo.pop()
            if n not in needed:
                needed.add(n)
                todo += calls[n]
        blocks = [self.data_block([(n, types[n]) for n in group]) for group in in_order(calls) if group[0] in needed]
        uses = "".join(f'use "{u}";\n' for u in dict.fromkeys(self.uses))
        return "\n".join([header + uses] + blocks + body)

    def starting(self, main):
        """The constant that ./obelisk compile starts: a function from String to String, with the references as they are after loading"""
        ty = main.result
        if len(main.params) > 1:
            var = next(v for v, c in self.of_var.items() if c is main)
            eff, refs = self.effect(var.eff)
            main.name = self.global_name("main_with_references")
            text = self.call(main, ["input", *(self.globals[v] for v in refs)])
            if written(eff):
                ty = self.result("String", eff & RAISE)
                text = f"(snd {self.state_type(written(eff))} {ty} {text})"
            old, main = main, self.new("main", [], [("input", "String")], ty, Scope())
            main.rules = [([("input", "String")], ["input"], text)]
        if ty != "String":
            raise Refused(f"`main` gives {ty}, not a string: handle every exception (`handle ... | _ => ...`)")
        return main

    def used_exceptions(self):
        # [WHY] An exception of the Basis that nothing raises would add a case to every handler.
        if not hasattr(self, "_used"):
            self._used = set(self.inference.raised)
        return self._used

    def data_block(self, types):
        """types: (name, data); several if they use each other"""
        types, comment = [(name, d.params, d.constructors) for name, d in types], types[0][1].comment
        letters = [chr(65 + i) for i in range(len(types[0][1]))]
        wholes = [f"({' '.join([name, *letters])})" if letters else name for name, _, _ in types]
        lines = [f"Type {types[0][0]}{''.join(f' ({a} : type)' for a in letters)}", "  Formation", *(f"    {w} : type ;" for w in wholes), "  Introduction"]
        for whole, (_, params, constructors) in zip(wholes, types):
            self.tyscope = dict(zip(params, letters))
            for c in constructors:
                names = Scope()
                for t in c.fields:
                    names.types[self.fresh(default_name(t), names)] = self.type(t)
                premises = " ".join(f"({n} : {t})" for n, t in names.types.items())
                text = " ".join([self.constructor(c), *letters, *names.types])
                lines.append(f"    {premises + ' |- ' if premises else ''}{f'({text})' if ' ' in text else text} : {whole} ;")
        self.tyscope = {}
        return comment_lines(comment) + "\n".join(lines) + NO_RULES

    def group_block(self, group):
        def premises(items):
            return "".join(f" ({n} : {t})" if not t.startswith("((") or " : Bool)" not in t or " : Bool)" != t[-8:] else f" ({n}{t[1:]}" for n, t in items)

        def head(c, args):
            parts = [c.name, *(n for n, _ in c.extra), *c.types, *args]
            return f"({' '.join(parts)})" if len(parts) > 1 else c.name

        def shared(c):
            return c.extra + [(a, "type") for a in c.types]
        first = group[0]
        comment = "".join(comment_lines(c.comment) for c in group if c.comment)
        # `./obelisk compile` starts the constant `main`, which must have a rule
        plain = first.name != "main" and len(group) == 1 and first.id not in first.calls and len(first.rules) == 1 and first.rules[0][1] == [n for n, _ in first.rules[0][0]]
        if plain:
            bound, _, right = first.rules[0]
            line = f"abbrevTerm {first.name}{premises(shared(first) + bound)} : {self.linked(first.result)} := {self.linked(right)} ;\n"
            return comment + line
        lines, rules = [], []
        for i, c in enumerate(group):
            lines.append(f"{'Const' if i == 0 else '  and'} {c.name}{premises(shared(c) + c.params)}{' |-' if shared(c) + c.params else ''} {head(c, [n for n, _ in c.params])} : {c.result} ;")
            for bound, left, right in c.rules:
                before = premises(shared(c) + bound).strip()
                equation = f"{head(c, left)} =COMP= {self.linked(right)} : {c.result} ;"
                rules.append(f"    {before}{' |- ' if before else ''}{equation}" if not before or len(before) + len(equation) < 130 else f"    {before}\n      |- {equation}")
        return comment + "\n".join(lines) + "\n  Computation\n" + "\n".join(rules) + "\nEnd ;\n"


# every type has the five sections, and an empty one says why (tests/test_type_sections.py)
NO_RULES = """
  Elimination
    # No rule: a function takes an element apart by its own Computation rules, one for each constructor.
  Computation
    # No rule, because there is no Elimination rule.
  Uniqueness
    # No rule, because there is no Elimination rule.
End ;
"""
BASIS_EXCEPTIONS = ("Match", "Bind", "Empty", "Option", "Subscript", "Div")


def comment_lines(text):
    return "".join(f"# {line}\n" for line in text.splitlines()) if text else ""


def in_order(calls):
    """calls: name -> the names that it uses. The names in groups, each after those that it uses; names that use each other are one group."""
    index, low, stack, found, limit = {}, {}, [], [], sys.getrecursionlimit()
    sys.setrecursionlimit(max(limit, 100000))

    def visit(n):
        index[n] = low[n] = len(index)
        stack.append(n)
        for m in sorted(calls[n]):
            if m not in index:
                visit(m)
                low[n] = min(low[n], low[m])
            elif m in stack:
                low[n] = min(low[n], index[m])
        if low[n] == index[n]:
            group = []
            while not group or group[-1] != n:
                group.append(stack.pop())
            found.append(sorted(group))
    for n in calls:
        if n not in index:
            visit(n)
    return found


def declared(text):
    text = re.sub(r"#.*", "", text)
    found = set(re.findall(r"^\s*(?:Type|Const|and|Axm|Thm|Schema|abbrev\w+)\s+([\w']+)", text, re.M))
    for block in re.findall(r"^(?:Type|Const)\s.*?^\s*End\s*;", text, re.M | re.S):
        for a, b in re.findall(r"(?:\|-|;|Formation|Introduction)\s*(?:([\w']+)|\(+([\w']+)\b(?!\s*:\s|\())", block):    # not a premise (x : A)
            found.add(a or b)
    return found


def substituted(t, new):
    t = S.prune(t)
    if isinstance(t, S.TV):
        return new.get(t, t)
    if isinstance(t, S.Arrow):
        return S.Arrow(substituted(t.a, new), substituted(t.b, new), t.eff)
    return S.Con(t.name, [substituted(a, new) for a in t.args]) if t.args else t


def parts_of(ty):
    """The number of separate arguments for an argument of this type: for a tuple its parts, for () none, else None."""
    ty = S.prune(ty)
    return len(ty.args) if isinstance(ty, S.Con) and ty.name == "*" else 0 if ty is S.UNIT else None


def default_name(ty):
    ty = S.prune(ty)
    return {"int": "n", "string": "s", "char": "c", "bool": "b", "list": "l", "*": "p", "option": "o"}.get(getattr(ty, "name", ""), "x")


def plain(p):
    """Whether the pattern consists of names and tuples only, so that it fits every value"""
    p = S.bare(p)
    return isinstance(p, S.Any) or isinstance(p, S.Fits) and p.c.data.name == "*" and all(plain(q) for q in p.subs)


def hint(p):
    return p.var.name if isinstance(p, S.As) or isinstance(p, S.Any) and p.var else "x" if isinstance(p, S.Any) else "p"


def small(e):
    """Whether a right side is written again in each rule: a few names, without `case`, `let` or `fn`."""
    if callable(e):
        return False
    count = 0
    todo = [e]
    while todo:
        x = todo.pop()
        count += 1
        if x.k not in ("name", "lit", "app", "tuple", "typed", "raise") or count > 9:
            return False
        todo += [v for v in x.__dict__.values() if isinstance(v, Node)] + getattr(x, "parts", [])
    return True


def translate(texts, folder, header=""):
    """(theory file for the program, warnings); folder: where the file is put, for its `use` lines"""
    import os
    std = os.path.relpath(ROOT / "program/obt/std", folder)
    general = set()
    texts = [text.replace("Thread.Mutex.mutex ()", "()") for text in texts]    # one thread needs no lock
    if any(re.search(r"\b(Vector|Array)\.", text) for text in texts):
        texts = [(ROOT / "tools/sml_vector.ML").read_text(), *texts]
    if any(re.search(r"\b(LESS|EQUAL|GREATER)\b", text) for text in texts):
        texts = ["datatype order = LESS | EQUAL | GREATER", *texts]
    while True:
        try:
            t = Translator(texts, ["sml.obt"], general)
            text = t.run(header)
            break
        except ForAnyType as found:
            general.add(found.args[0])
    left = [f"left out: {x}" for x in t.inference.left]
    return re.sub(r'^use "', lambda _: f'use "{std}/', text, flags=re.M), t.warnings + left


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("files", nargs="+", type=Path)
    parser.add_argument("-o", "--output", type=Path, required=True)
    options = parser.parse_args()
    try:
        text, warnings = translate([f.read_text(encoding="utf-8") for f in options.files], options.output.resolve().parent,
                                   f"# {options.output.name}: from {', '.join(f.name for f in options.files)} by tools/sml_to_obt.py\n")
    except Refused as refused:
        sys.exit(f"not translated: {refused}")
    options.output.write_text(text, encoding="utf-8")
    for w in dict.fromkeys(warnings):
        print(w, file=sys.stderr)


if __name__ == "__main__":
    main()
