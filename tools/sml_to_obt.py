#!/usr/bin/env python3
"""Translates Standard ML to a theory file, with every type written.

    python3 tools/sml_to_obt.py FILE.ML ... -o FILE.obt

The files are read in this order, as one program. What is written:
- a datatype becomes a type, a function becomes a constant with one rule for each case, and no two rules fit the same arguments. A
  function without cases becomes an abbreviation. An inner `case` and an inner function become constants of their own.
- a function that may raise an exception gives an (Outcome Exn A), see program/obt/std/sml.obt. tools/sml_types.py finds which do.
- a top-level value that is computed with such functions gets some value if an exception is raised; `noExceptions` says that none is.
  A program that uses the translation has to look at it, since Standard ML would stop there.
- int and char become Nat. So `a - b` is 0 where Standard ML gives a negative number; each `-` is reported, and a negative literal refused.
Refused, with the line: references, `while`, functors, a function with `=` or `<` that is used at two types, `val rec`, and what tools/sml_basis.ML lacks.

Translated, but not run: a list of functions or a pair with one, reported too. The programs that `./obelisk compile` makes stop at a rule
that names a type twice if that type is one of functions.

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
    "^": ("string * string -> string", "(cat {0} {1})"), "@": ("'a list * 'a list -> 'a list", "(append {A} {0} {1})"),
    "not": ("bool -> bool", "(notb {0})"), "List.length": ("'a list -> int", "(length {A} {0})"), "length": ("'a list -> int", "(length {A} {0})"),
    "size": ("string -> int", "(size {0})"), "String.size": ("string -> int", "(size {0})"), "str": ("char -> string", "(charString {0})"),
    "String.str": ("char -> string", "(charString {0})"), "ord": ("char -> int", "{0}"), "Char.ord": ("char -> int", "{0}"),
    "String.explode": ("string -> char list", "(codes {0})"), "explode": ("string -> char list", "(codes {0})"),
    "String.implode": ("char list -> string", "(fromCodes {0})"), "implode": ("char list -> string", "(fromCodes {0})"),
    "Int.toString": ("int -> string", "(fromCodes (decimal {0}))"),
}
USES = ["sml.obt", "decimal.obt"]
KEYWORDS = set("""Type Const Axm Thm Schema Example Counterexample abbrevTerm abbrevPrf End Computation Formation Introduction Elimination Uniqueness
and use type Section Variable let in where calc Notation by from have show assume take fn Pi Sigma discouraged checked axiom""".split())
WORD = re.compile(r'"(?:[^"\\]|\\.)*"|[\w\']+')
BINDER = re.compile(r"\((?:fn|Pi) \(([\w']+) :|\b([A-Za-z_][\w']*)\. ")
CALL = re.compile(r"(\(?)\x01(\d+)\x02")


def words(text):
    return {w for w in WORD.findall(CALL.sub(" ", text)) if w[0] != '"'}


def atomic(text):
    return " " not in text or text[0] == '"' and text.count('"') == 2


class Steps(str):
    """The text of a computation that may raise, with its steps (name, type, text) and its value, which does not: an expression
    around it can take over the steps."""

    def __new__(cls, text, binders, value):
        self = super().__new__(cls, text)
        self.binders, self.value = binders, value
        return self


class Scope:
    """types: the variables that may occur, with their types; values: the text that stands for a variable of the program"""

    def __init__(self, types=None, values=None):
        self.types, self.values = dict(types or {}), dict(values or {})

    def copy(self):
        return Scope(self.types, self.values)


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


class Translator:
    def __init__(self, texts, uses=()):
        basis = (ROOT / "tools/sml_basis.ML").read_text()
        self.inference = S.Inference(basis, PRIMITIVES)
        self.program = self.inference.run(texts)
        self.uses = uses
        self.constants, self.of_var, self.records, self.equalities, self.data_names, self.data = [], {}, {}, {}, {}, []
        self.warnings, self.tyscope, self.owner, self.copies, self.checks, self.blocks = [], {}, "", {}, [], []
        self.taken = set(KEYWORDS) | {"Exn"}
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
        elif isinstance(x, Node):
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
        if value and name in self.locals:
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
            return f"(Pi (x : {self.type(t.a)}) -> {self.outcome(self.type(t.b), t.eff.raises())})"
        args = [self.type(a) for a in t.args]
        if any(a.startswith("(Pi ") for a in args):
            self.warnings.append(f"functions as parts of a value, {S.shown(t)}: the compiled program stops where it compares their types")
        if t.name == "*":
            return self.product(args)
        if t.name[0] == "{":
            head = self.record(t.name)
        else:
            head = {"int": "Nat", "char": "Nat", "string": "String", "bool": "Bool", "unit": "Unit", "exn": "Exn", "list": "List",
                    "option": "Option"}.get(t.name) or self.data_names[t.name]
        return f"({' '.join([head, *args])})" if args else head

    @staticmethod
    def product(args):
        return args[0] if len(args) == 1 else f"(Prod {args[0]} {Translator.product(args[1:])})"

    @staticmethod
    def outcome(ty, raises):
        return f"(Outcome Exn {ty})" if raises else ty

    def record(self, name):
        if name not in self.records:
            labels = name.strip("{}").split(",")
            c = S.record_constructor(labels)
            self.records[name] = (self.global_name("Record_" + "_".join(labels)), self.constructor(c), labels)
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

    # ---- expressions: each gives (text, whether it may raise); a text that may raise has the type (Outcome Exn A) ----
    def wrapped(self, found, ty, raises=True):
        text, raised = found
        assert raises or not raised, text
        return f"(returned Exn {ty} {text})" if raises and not raised else text

    def values(self, exprs, scope, ty, then):
        """then(texts, scope) with the values of the expressions, computed from left to right; ty: the type of the result"""
        done, binders, inner = [], [], scope.copy()
        for e in exprs:
            text, raises = self.tr(e, inner)
            if raises and isinstance(text, Steps):
                binders += text.binders
                inner.types.update({x: a for x, a, _ in text.binders})
                text = text.value
            elif raises:
                x, a = self.fresh("r", inner), self.type(e.ty)
                inner.types[x] = a
                binders.append((x, a, text))
                text = x
            done.append(text)
        text, raises = then(done, inner)
        value, steps = None if raises else text, list(binders)
        if binders and text == binders[-1][0]:    # the value of the last step is the result
            text, raises = binders.pop()[2], True
        for x, a, r in reversed(binders):
            text, raises = f"(bindR Exn {a} {ty} {r} ({x}. {self.wrapped((text, raises), ty)}))", True
        return Steps(text, steps, value) if steps and value is not None else text, raises

    def let(self, hint, a, text, b, scope, then):
        """then(name) where the name stands for the text of type a; b: the type of the result. A short text is put in directly."""
        if atomic(text):
            return then(text, scope)
        inner, x = scope.copy(), self.fresh(hint, scope)
        inner.types[x] = a
        body, raises = then(x, inner)
        return f"(letIn {a} {self.outcome(b, raises)} {text} ({x}. {body}))", raises

    def tr(self, e, scope):
        return getattr(self, "t_" + e.k)(e, scope)

    def t_lit(self, e, _):
        return self.literal(e.value, e.kind, e.line), False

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
        return self.values(e.parts, scope, self.type(e.ty), lambda texts, _: (self.tuple(types, texts), False))

    def t_record(self, e, scope):
        self.type(e.ty)
        c = S.record_constructor(sorted(e.fields))
        # the fields are computed in the order of the program
        names = list(e.fields)
        return self.values([e.fields[n] for n in names], scope, self.type(e.ty),
                           lambda texts, _: (self.built(c, e.ty, [texts[names.index(n)] for n in sorted(names)]), False))

    def t_if(self, e, scope):
        ty = self.type(e.ty)
        return self.values([e.c], scope, ty, lambda c, inner: self.choice(c[0], self.tr(e.a, inner), self.tr(e.b, inner), ty))

    def choice(self, c, a, b, ty):
        raises = a[1] or b[1]
        return f"(ite {self.outcome(ty, raises)} {c} {self.wrapped(a, ty, raises)} {self.wrapped(b, ty, raises)})", raises

    def t_andalso(self, e, scope):
        def then(c, inner):
            b = self.tr(e.b, inner)
            return self.choice(c[0], b, ("false", False), "Bool") if b[1] else (f"(andb {c[0]} {b[0]})", False)
        return self.values([e.a], scope, "Bool", then)

    def t_orelse(self, e, scope):
        def then(c, inner):
            b = self.tr(e.b, inner)
            return self.choice(c[0], ("true", False), b, "Bool") if b[1] else (f"(orb {c[0]} {b[0]})", False)
        return self.values([e.a], scope, "Bool", then)

    def t_raise(self, e, scope):
        ty = self.type(e.ty)
        return self.values([e.e], scope, ty, lambda x, _: (f"(raised Exn {ty} {x[0]})", True))

    def t_handle(self, e, scope):
        text, raises = self.tr(e.e, scope)
        if not raises:
            return text, False
        ty, inner = self.type(e.ty), scope.copy()
        x = self.fresh("x", scope)
        inner.types[x] = "Exn"
        handler, raises = self.match([(x, S.EXN)], e.rows, e.ty, inner, lambda t: (f"(raised Exn {ty} {t[0]})", True))
        return f"({'catchR' if raises else 'catchV'} Exn {ty} {text} ({x}. {handler}))", raises

    def t_fn(self, e, scope):
        ty, inner = S.prune(e.ty), scope.copy()
        first = S.bare(e.rows[0][0][0])
        x = self.fresh(first.var.name if isinstance(first, S.Any) and first.var else "x", scope)
        a = inner.types[x] = self.type(ty.a)
        body = self.match([(x, ty.a)], e.rows, ty.b, inner)
        return f"(fn ({x} : {a}) => {self.wrapped(body, self.type(ty.b), ty.eff.raises())})", False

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
        ty = self.type(result)
        e, fits = d.e, d.fits
        while e.k == "typed":
            e = e.e
        if e.k == "tuple" and isinstance(fits, S.Fits) and len(e.parts) > 1:
            pairs = list(zip(fits.subs, e.parts))
        else:
            pairs = [(fits, d.e)]

        def bind(texts, inner):
            def step(i, inner, new):
                if i == len(pairs):
                    inner = inner.copy()
                    inner.values.update(new)
                    return then(inner)
                p, part = pairs[i]
                if isinstance(p, S.Any):
                    if not p.var:
                        return step(i + 1, inner, new)
                    return self.let(p.var.name, self.type(part.ty), texts[i], ty, inner,
                                    lambda x, there: step(i + 1, there, {**new, p.var: x}))
                def rest(there):
                    return step(i + 1, there, {**new, **there.values})
                return self.match([(texts[i], part.ty)], [([p], rest)], result, inner)
            return step(0, inner, {})
        return self.values([part for _, part in pairs], scope, ty, bind)

    # ---- application ----
    def t_name(self, e, scope):
        v = e.var
        if v in scope.values:
            return scope.values[v], False
        if isinstance(v, S.Var) and v.kind in ("local", "val"):
            return self.call(self.of_var[v], self.type_arguments(e)), False
        if isinstance(v, S.Constructor) and not v.carries:
            return self.built(v, e.ty, []), False
        return self.function_value(e, e.ty, [], scope), False

    def type_arguments(self, e):
        return [self.type(t) for t in (e.inst if len(e.inst) == len(e.var.vars) else e.var.vars)]

    def signature(self, e):
        """For a name of a function: (for each argument the number of its parts or None, what gives the call from all parts, whether that may raise)"""
        v = e.var
        if e.k == "select":
            record = S.prune(e.ty).a
            return [None], lambda x, scope: self.selected(record, e.label, x[0]), False
        if isinstance(v, S.Constructor):
            n = len(v.fields)
            ty = S.prune(e.ty).b
            return [n if n > 1 else None], lambda x, scope: self.built(v, ty, x), False
        ty, groups = v.ty, []
        for _ in range(v.arity if v.kind == "fun" else 1):
            ty = S.prune(ty)
            groups.append(parts_of(ty.a))
            ty = ty.b
        if v.kind == "prim":
            return groups, lambda x, scope: self.primitive(e, x, scope), False
        types = self.type_arguments(e)
        constant = self.of_var.get(v) or self.basis_function(v)
        return groups, lambda x, scope: self.call(constant, types + x), v.eff.raises()

    def split(self, text, ty, n):
        """the texts of the parts of an argument that is given as separate arguments"""
        if n is None:
            return [text]
        types = [self.type(t) for t in S.prune(ty).args]
        return [self.part(types, text, i) for i in range(n)]

    def function_value(self, e, ty, done, scope):
        """The function e as a value of the type ty, after the argument texts `done`"""
        groups, give, raises = self.signature(e)

        def more(ty, i, done, scope):
            if i == len(groups):
                return give(done, scope), raises
            ty, inner = S.prune(ty), scope.copy()
            x = self.fresh("x", scope)
            a = inner.types[x] = self.type(ty.a)
            body = more(ty.b, i + 1, done + self.split(x, ty.a, groups[i]), inner)
            return f"(fn ({x} : {a}) => {self.wrapped(body, self.type(ty.b), ty.eff.raises())})", False
        n = 0
        while n < len(groups) and done and sum(1 if g is None else g for g in groups[:n]) < len(done):
            n += 1
        return more(ty, n, done, scope)[0]

    def t_select(self, e, scope):
        e.var = None
        return self.function_value(e, e.ty, [], scope), False

    def t_app(self, e, scope):
        head, args = e, []
        while head.k == "app":
            args.insert(0, head)
            head = head.f
        result = self.type(e.ty)
        if head.k == "fn":    # (fn p => e) x is a `case`
            first, rest = args[0], args[1:]
            return self.values([first.x], scope, result, lambda t, inner: self.applied(
                self.match([(t[0], first.x.ty)], head.rows, first.ty, inner), first.ty, rest, inner))
        if head.k == "select":
            head.var = None
        elif head.k != "name" or head.var in scope.values or isinstance(head.var, S.Var) and head.var.kind in ("local", "val"):
            return self.values([head], scope, result, lambda t, inner: self.applied((t[0], False), head.ty, args, inner))
        groups, give, raises = self.signature(head)
        now = args[:len(groups)]
        exprs, shape = [], []
        for app, n in zip(now, groups):
            x = app.x
            while x.k == "typed":
                x = x.e
            if n is not None and x.k == "tuple":
                exprs += x.parts
                shape += [(None, None)] * n
            else:
                exprs.append(app.x)
                shape.append((n, app.x.ty))

        def then(texts, inner):
            def ready(i, done, inner):
                if i == len(texts):
                    if len(now) < len(groups):
                        return self.function_value(head, now[-1].ty, done, inner), False
                    return self.applied((give(done, inner), raises), now[-1].ty, args[len(groups):], inner)
                n, ty = shape[i]
                if n is None and len(now) == len(groups):
                    return ready(i + 1, done + [texts[i]], inner)
                a = self.type(ty if ty else exprs[i].ty)
                return self.let("p", a, texts[i], result, inner, lambda x, there: ready(i + 1, done + (self.split(x, ty, n) if ty else [x]), there))
            return ready(0, [], inner)
        return self.values(exprs, scope, result, then)

    def applied(self, found, ty, apps, scope):
        """a function value applied to the arguments of the applications `apps`, one after the other"""
        if not apps:
            return found
        ty, app, result = S.prune(ty), apps[0], self.type(apps[-1].ty)
        text, raises = found
        if raises:
            x, inner = self.fresh("f", scope), scope.copy()
            a = inner.types[x] = self.type(ty)
            return f"(bindR Exn {a} {result} {text} ({x}. {self.wrapped(self.applied((x, False), ty, apps, inner), result)}))", True
        return self.values([app.x], scope, result, lambda t, inner: self.applied((f"({text} {t[0]})", ty.eff.raises()), app.ty, apps[1:], inner))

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
                raised.append(t.eff.raises())
            for p in S.parts(t):
                flags(p)
        flags(v.ty)
        key = (v.basis.name, tuple(raised), v.eff.raises())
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
        self.type(record)
        name, c, labels = self.records[record.name]
        key = (record.name, label)
        if key not in self.copies:
            types = [f"A{i + 1}" for i in range(len(labels))]
            ty, result = f"({' '.join([name, *types])})", types[labels.index(label)]
            const = self.copies[key] = self.new(self.global_name(f"get_{label}_of_{name}"), types, [("r", ty)], result, Scope())
            fields = [(self.fresh(n, Scope()), t) for n, t in zip(labels, types)]
            const.rules = [(fields, [f"({' '.join([c, *types, *(n for n, _ in fields)])})"], fields[labels.index(label)][0])]
        return self.call(self.copies[key], [self.type(a) for a in record.args] + [text])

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
        types = [self.type(a) for a in ty.args]
        inner = [f"(x. y. {self.equality(a, line)('x', 'y')})" for a in ty.args]
        if ty.name == "*":
            def tupled(types, inner):
                if len(types) == 2:
                    return f"(eqProd {' '.join(types + inner)}"
                return f"(eqProd {types[0]} {self.product(types[1:])} {inner[0]} (x. y. {tupled(types[1:], inner[1:])} x y))"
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
                there, names = Scope(scope.outer.types, scope.outer.values) if hasattr(scope, "outer") else scope.copy(), []
                for v in texts:
                    name = self.fresh(v.name, there)
                    there.types[name] = self.type(v.ty)
                    there.values[v] = name
                    names.append((name, self.type(v.ty)))
                const = self.new(self.global_name(self.owner + "_else"), [], names, None, there)
                body, raises = self.do(row.e, there)
                const.result = self.outcome(self.type(ty), raises)
                const.rules = [(names, [n for n, _ in names], body)]
                row.count[1] = (const, raises, list(texts))
            const, raises, order = row.count[1]
            found = self.call(const, [texts[v] for v in order]), raises
        else:
            inner.values.update(texts)
            found = self.do(row.e, inner)
        if literals:
            tests = [f"({'eqString' if p.ty is S.STRING else 'eqNat'} {t} {self.literal(p.value, {'string': 'string', 'char': 'char'}.get(p.ty.name, 'number'))})"
                     for t, p in literals]
            test = tests[-1]
            for t in reversed(tests[:-1]):
                test = f"(andb {t} {test})"
            found = self.choice(test, found, self.rest(leaf, scope, bound, ty, fail), self.type(ty))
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
        raises = self.rules(const, roots, leaves, ty, scope, fail)
        return self.call(const, [t for t, _ in args]), raises

    def no_match(self, ty):
        return f"(raised Exn {self.type(ty)} {self.constructor(self.inference.match)})", True

    def rules(self, const, roots, leaves, ty, scope, fail, raises=None):
        """The rules of a constant, one for each leaf. raises: known for a function, else found here"""
        found = []
        for leaf in leaves:
            inner, bound = scope.copy(), {}
            inner.outer = scope
            left = [self.shown(p, leaf.state, inner, bound) for p in roots]
            failed = fail(left) if leaf.row is None or leaf.literals else None
            found.append((bound, left, self.right_side(leaf, inner, bound, ty, failed)))
        raises = any(r[1] for _, _, r in found) if raises is None else raises
        for bound, left, right in found:
            const.rules.append(([(n, self.type(p.ty)) for p, n in bound.items()], left, self.wrapped(right, self.type(ty), raises)))
        const.result = self.outcome(self.type(ty), raises)
        return raises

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
        names = scope.copy()
        const.params = []
        for pos in roots:
            name = self.fresh(pos.hint or default_name(pos.ty), names)
            names.types[name] = self.type(pos.ty)
            const.params.append((name, self.type(pos.ty)))
        self.rules(const, roots, leaves, f.result, scope, lambda _: self.no_match(f.result), f.eff.raises())
        for i, (bound, left, right) in enumerate(const.rules):
            const.rules[i] = (bound, left, right)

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
        elif d.k == "fun":
            self.tyscope = {}
            self.functions(d, Scope())
        elif d.k == "val":
            self.tyscope = {}
            self.value(d)

    def value(self, d):
        e, p = d.e, d.fits
        while e.k == "typed":
            e = e.e
        if e.k == "tuple" and isinstance(p, S.Fits):
            pairs = list(zip(p.subs, e.parts))
        else:
            pairs = [(p, d.e)]
        for i, (p, part) in enumerate(pairs):
            if isinstance(p, S.Any) and not p.var:
                continue
            name = p.var.name if isinstance(p, S.Any) else "value"
            types = []
            for v in p.var.vars if isinstance(p, S.Any) else []:
                self.tyscope[v] = chr(65 + len(types))
                types.append(self.tyscope[v])
            const = self.new(self.global_name(name, True), types, [], None, Scope(), d.comment if i == 0 else "")
            self.owner = const.name
            self.computed(const, self.tr(part, Scope()), part.ty, d.line)
            if isinstance(p, S.Any):
                self.of_var[p.var] = const
                continue
            found = []
            self.bound_in(p, found)
            for v in found:
                there = self.of_var[v] = self.new(self.global_name(v.name, True), [], [], None, Scope())
                self.owner = there.name
                self.computed(there, self.match([(self.call(const, []), part.ty)], [([p], lambda s, v=v: (s.values[v], False))], v.ty, Scope()),
                              v.ty, d.line)
        self.owner = ""

    def computed(self, const, found, ty, line):
        """Gives the constant of a top-level value its value; if that may raise, also a constant for the outcome."""
        (text, raises), shown = found, self.type(ty)
        if raises:
            outcome = self.new(self.global_name(const.name + "_outcome"), [], [], self.outcome(shown, True), Scope())
            outcome.rules = [([], [], text)]
            self.checks.append(f"(isReturned Exn {shown} {self.call(outcome, [])})")
            text = f"(okOr Exn {shown} {self.call(outcome, [])} {self.default(ty, line)})"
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
                self.blocks.append(d.data)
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
        index, low, stack, found, sys_limit = {}, {}, [], [], sys.getrecursionlimit()
        sys.setrecursionlimit(max(sys_limit, 100000))

        def visit(n):
            index[n] = low[n] = len(index)
            stack.append(n)
            for m in sorted(self.constants[n].calls):
                if m not in index:
                    visit(m)
                    low[n] = min(low[n], low[m])
                elif m in stack:
                    low[n] = min(low[n], index[m])
            if low[n] == index[n]:
                group = []
                while not group or group[-1] != n:
                    group.append(stack.pop())
                found.append([self.constants[m] for m in sorted(group)])
        for c in self.constants:
            if c.id not in index:
                visit(c.id)
        return found

    def run(self, header=""):
        self.types_of(self.program)
        self.exceptions = [c for c in self.inference.exn.constructors if c.name not in BASIS_EXCEPTIONS or c in self.used_exceptions()]
        for d in self.program:
            self.declaration(d)
        for c in self.constants:
            if c.name == "main" and c.result != "String":
                raise Refused(f"`main` gives {c.result}, not a string: handle every exception (`handle ... | _ => ...`)")
        blocks = [self.data_block([(self.data_names[d.name], d.params, d.constructors) for d in block], block[0].comment) for block in self.blocks]
        exn = self.data_block([("Exn", [], self.exceptions)], "the exceptions of the program") if any(re.search(r"\bExn\b", t) for c in self.constants for t in [c.result, *(r[2] for r in c.rules)]) else ""
        if self.checks:
            const = self.new(self.global_name("noExceptions"), [], [], "Bool", Scope(), "whether every value above was computed without an exception")
            text = self.checks[-1]
            for c in reversed(self.checks[:-1]):
                text = f"(andb {c} {text})"
            const.rules = [([], [], text)]
        self.close()
        body = [self.group_block(g) for g in self.components()]
        records = [f"Type {name} {' '.join(f'(A{i + 1} : type)' for i in range(len(ls)))}\n  Formation\n    ({name} {' '.join(f'A{i + 1}' for i in range(len(ls)))}) : type ;\n"
                   f"  Introduction\n    {' '.join(f'({self.fresh(n, Scope())} : A{i + 1})' for i, n in enumerate(ls))}\n"
                   f"      |- ({c} {' '.join(f'A{i + 1}' for i in range(len(ls)))} {' '.join(self.fresh(n, Scope()) for n in ls)}) : ({name} {' '.join(f'A{i + 1}' for i in range(len(ls)))}) ;{NO_RULES}"
                   for name, c, ls in self.records.values()]
        uses = "".join(f'use "{u}";\n' for u in dict.fromkeys(self.uses))
        return "\n".join([header + uses] + records + [b for b in blocks + [exn] if b] + body)

    def used_exceptions(self):
        # [WHY] An exception of the Basis that nothing raises would add a case to every handler.
        if not hasattr(self, "_used"):
            self._used = set(self.inference.raised)
        return self._used

    def data_block(self, types, comment):
        """types: (name, parameters, constructors); several if they use each other"""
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
            parts = [c.name, *c.types, *(n for n, _ in c.extra), *args]
            return f"({' '.join(parts)})" if len(parts) > 1 else c.name

        def shared(c):
            return [(a, "type") for a in c.types] + c.extra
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
            lines.append(f"{'Const' if i == 0 else '  and'} {c.name}{premises(shared(c) + c.params)} |- {head(c, [n for n, _ in c.params])} : {c.result} ;")
            for bound, left, right in c.rules:
                before = premises(shared(c) + bound).strip()
                equation = f"{head(c, left)} =COMP= {self.linked(right)} : {c.result} ;"
                rules.append(f"    {before}{' |- ' if before else ''}{equation}" if len(before) + len(equation) < 130 else f"    {before}\n      |- {equation}")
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
BASIS_EXCEPTIONS = ("Match", "Bind", "Empty", "Option", "Subscript")


def comment_lines(text):
    return "".join(f"# {line}\n" for line in text.splitlines()) if text else ""


def declared(text):
    text = re.sub(r"#.*", "", text)
    found = set(re.findall(r"^\s*(?:Type|Const|and|Axm|Thm|Schema|abbrev\w+)\s+([\w']+)", text, re.M))
    for block in re.findall(r"^(?:Type|Const)\s.*?^\s*End\s*;", text, re.M | re.S):
        found |= set(re.findall(r"(?:\|-|;|Formation|Introduction)\s*\(*([\w']+)\b(?!\s*:\s|\()", block))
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
    t = Translator(texts, ["sml.obt"])
    text = t.run(header)
    return re.sub(r'^use "', lambda _: f'use "{std}/', text, flags=re.M), t.warnings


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
