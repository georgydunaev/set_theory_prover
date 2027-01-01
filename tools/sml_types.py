"""The types of a Standard ML program (tools/sml_syntax.py), and which functions may raise an exception, for tools/sml_to_obt.py.

Types are found as in Hindley and Milner. Every arrow a -> b also has an effect: whether applying the function may raise, and which references
it reads and writes. An exception comes from `raise`, from a match that leaves a case out, and from applying a function whose arrow has it; `handle`
takes it away if its last rule fits every exception. A reference is known by the variable of `val x = ref e`: one that is passed on as a value is refused. Nothing here is trusted: the type checker of theory files checks the types of what is written."""
import copy

from tools.sml_syntax import Node, Parser, Refused, program


class Effect:
    """What applying a function may do. direct: "raise", ("r", x) and ("w", x) for reading and writing the reference x; sources: effects that
    are part of this one; quiet: the same without "raise"; own: references that are made inside, so nobody else sees them."""

    def __init__(self):
        self.ref, self.direct, self.sources, self.quiet, self.own, self.solved = None, set(), [], [], set(), None

    def root(self):
        while self.ref:
            self = self.ref
        return self

    def solve(self):
        """The effect as a set, once all types are known"""
        first = self.root()
        if first.solved is None:
            nodes, todo = {}, [first]
            while todo:
                e = todo.pop()
                if id(e) not in nodes:
                    nodes[id(e)] = e
                    todo += [x.root() for x in e.sources + e.quiet]
            found, changed = {n: set(e.direct) - {(k, x) for x in e.own for k in "rw"} for n, e in nodes.items()}, True
            while changed:
                changed = False
                for n, e in nodes.items():
                    new = set().union(*(found[id(x.root())] for x in e.sources), *(found[id(x.root())] - {"raise"} for x in e.quiet))
                    new = {x for x in new if x == "raise" or x[1] not in e.own} - found[n]
                    if new:
                        found[n] |= new
                        changed = True
            for n, e in nodes.items():
                e.solved = frozenset(found[n])
        return first.solved

    def join(self, other):
        a, b = self.root(), other.root()
        if a is not b:
            a.ref = b
            b.direct |= a.direct
            b.own |= a.own
            b.sources += a.sources
            b.quiet += a.quiet


class TV:
    """A type variable; fields: those that a record type for it must have; name: the letter of a parameter of a datatype.
    compared: `=` or `<` is used at this type. Such a variable is not generalised (d_fun)."""

    def __init__(self, level, name=None):
        self.ref, self.level, self.name, self.fields, self.compared = None, level, name, None, False


class Con:
    def __init__(self, name, args=()):
        self.name, self.args = name, list(args)


class Arrow:
    def __init__(self, a, b, eff=None):
        self.a, self.b, self.eff = a, b, eff or Effect()


def prune(t):
    while isinstance(t, TV) and t.ref:
        t = t.ref
    return t


def parts(t):
    return t.args if isinstance(t, Con) else [t.a, t.b] if isinstance(t, Arrow) else []


def variables(t, found):
    t = prune(t)
    if isinstance(t, TV):
        if t not in found:
            found.append(t)
    for p in parts(t):
        variables(p, found)
    return found


def alike(t, u):
    """the same type; types of functions do not count, because their effects may differ"""
    t, u = prune(t), prune(u)
    return t is u or isinstance(t, Con) and isinstance(u, Con) and t.name == u.name and len(t.args) == len(u.args) and all(map(alike, t.args, u.args))


def shown(t):
    t = prune(t)
    if isinstance(t, TV):
        return "'" + (t.name or "a")
    return f"({shown(t.a)} -> {shown(t.b)})" if isinstance(t, Arrow) else f"{t.name}({', '.join(map(shown, t.args))})" if t.args else t.name


INT, STRING, CHAR, BOOL, UNIT, EXN = (Con(n) for n in ("int", "string", "char", "bool", "unit", "exn"))


ORDER = ("<", ">", "<=", ">=")


def tuple_type(items):
    return UNIT if not items else items[0] if len(items) == 1 else Con("*", items)


class Data:
    """A datatype: params are type variables, constructors in order."""

    def __init__(self, name, params, comment=""):
        self.name, self.params, self.constructors, self.comment = name, params, [], comment


class Constructor:
    """fields: the types of its arguments; a product after `of` gives several. carries: it has something after `of`."""

    def __init__(self, name, data, fields, carries):
        self.name, self.data, self.fields, self.carries = name, data, fields, carries
        data.constructors.append(self)


class Var:
    """A name of a value. is_ref: made by `val x = ref e`; serial: gives references an order. kind: fun (arity, eff: the effect of its body), val, local, prim, basis; vars: the type variables of its scheme."""

    count = 0

    def __init__(self, name, ty, kind="local", **more):
        self.name, self.ty, self.kind, self.vars, self.owner, self.is_ref, self.home = name, ty, kind, [], None, False, None
        Var.count += 1
        self.serial = Var.count
        self.__dict__.update(more)


class LeftOut:
    """A name whose declaration is not translated, with the reason"""

    def __init__(self, reason):
        self.reason = reason


class Env:
    def __init__(self, parent=None):
        self.parent, self.values, self.types, self.structures = parent, {}, {}, {}

    def find(self, table, name):
        env = self
        while env:
            if name in getattr(env, table):
                return getattr(env, table)[name]
            env = env.parent
        if "." in name:
            first, rest = name.split(".", 1)
            inner = self.find("structures", first)
            return inner and inner.find_here(table, rest)
        return None

    def find_here(self, table, name):
        if "." in name:
            first, rest = name.split(".", 1)
            return first in self.structures and self.structures[first].find_here(table, rest)
        return getattr(self, table).get(name)

    def add(self, other):
        for table in ("values", "types", "structures"):
            getattr(self, table).update(getattr(other, table))


# ---- patterns in the form that the translation uses ----
class Any:
    def __init__(self, var=None):
        self.var = var


class Fits:
    """The constructor c with patterns for its fields; whole: a variable for all of them together."""

    def __init__(self, c, subs, whole=None):
        self.c, self.subs, self.whole = c, subs, whole


class Literal:
    def __init__(self, value, ty):
        self.value, self.ty = value, ty


class As:
    def __init__(self, var, p):
        self.var, self.p = var, p


def bare(p):
    while isinstance(p, As):
        p = p.p
    return p


def product(n):
    data = Data("*", [TV(0) for _ in range(n)])
    return Constructor("*", data, data.params, True)


PRODUCTS = {n: product(n) for n in range(2, 12)}


def exhaustive(rows, width):
    """Whether one of the rows of patterns fits every value."""
    if not rows:
        return False
    if not width:
        return True
    first = [bare(r[0]) for r in rows]
    fits = [p.c for p in first if isinstance(p, Fits)]
    if not fits or fits[0].data.name == "exn":    # there may always be another exception
        return exhaustive([r[1:] for r, p in zip(rows, first) if isinstance(p, Any)], width - 1)
    data = fits[0].data
    return all(
        exhaustive([(p.subs if isinstance(p, Fits) else [Any()] * len(c.fields)) + r[1:] for r, p in zip(rows, first)
                    if isinstance(p, Any) or isinstance(p, Fits) and p.c is c], len(c.fields) + width - 1) for c in data.constructors)


class Inference:
    def __init__(self, basis, primitives):
        """basis: SML text of functions of the Basis; primitives: name -> (type, what the translation writes)"""
        self.local_uses = {}    # a function inside another one, for any type -> the places that use it
        self.record_names = {}    # the labels of a record type -> the name of its `type` declaration
        self.level, self.eff, self.current, self.copies, self.unresolved = 0, Effect(), None, [], []
        self.exn = Data("exn", [])
        top = Env()
        for t in (INT, STRING, CHAR, BOOL, UNIT, EXN):
            top.types[t.name] = ("data", None, t)
        self.bool, self.list, self.option, self.order = Data("bool", []), Data("list", [TV(0, "a")]), Data("option", [TV(0, "a")]), Data("order", [])
        for name in ("true", "false"):
            top.values[name] = Constructor(name, self.bool, [], False)
        a, b = self.list.params[0], self.option.params[0]
        top.values.update({"nil": Constructor("nil", self.list, [], False), "::": Constructor("::", self.list, [a, Con("list", [a])], True),
                           "NONE": Constructor("NONE", self.option, [], False), "SOME": Constructor("SOME", self.option, [b], True)})
        for name in ("LESS", "EQUAL", "GREATER"):
            top.values[name] = Constructor(name, self.order, [], False)
        for name, arity in (("list", 1), ("option", 1), ("order", 0)):
            top.types[name] = ("data", getattr(self, name), Con(name))
        top.structures = {n: Env() for n in ("List", "ListPair", "String", "Int", "Char", "Bool", "Option", "IntInf")}
        for name in ("Int", "IntInf"):
            top.structures[name].types["int"] = top.types["int"]
        top.types["ref"] = ("data", None, Con("ref"))
        self.top = top
        for name in ("Match", "Bind", "Empty", "Option", "Subscript", "Div"):
            top.values[name] = Constructor(name, self.exn, [], False)
        top.values["Fail"] = Constructor("Fail", self.exn, [STRING], True)
        self.partial, self.left, self.reference = False, [], None
        self.match, self.raised = top.values["Match"], []
        for name, (ty, _) in primitives.items():
            var = Var(name, self.type(Parser(ty).type(), top, written := {}), "prim")
            var.vars = list(written.values())
            self.place(top, name, var)
        for d in program(basis):
            for f in d.decls if d.k == "structure" else [d]:
                for g in f.functions:
                    var = Var(f"{d.name}.{g.name}" if d.k == "structure" else g.name, None, "basis", decl=g)
                    self.place(top, var.name, var)
                    if d.k == "structure" and d.name in ("List", "Option"):
                        top.values.setdefault(g.name, var)

    @staticmethod
    def place(top, name, var):
        *path, last = name.split(".")
        (top.structures.setdefault(path[0], Env()) if path else top).values[last] = var

    # ---- types ----
    def type(self, t, env, written):
        """written: the type variables that the declaration writes"""
        if t.k == "tyvar":
            return written.setdefault(t.name.strip("'"), TV(self.level, None))
        if t.k == "arrow":
            return Arrow(self.type(t.a, env, written), self.type(t.b, env, written))
        if t.k == "product":
            return Con("*", [self.type(p, env, written) for p in t.parts])
        if t.k == "record":
            labels = sorted(t.fields)
            return Con("{" + ",".join(labels) + "}", [self.type(t.fields[n], env, written) for n in labels])
        found = env.find("types", t.name)
        if not found:
            raise Refused(f"line {t.line}: the type {t.name} is not translated")
        args = [self.type(p, env, written) for p in t.args]
        if found[0] == "data":
            return Con(found[2].name, args) if args else found[2]
        _, params, body, there = found
        return self.type(body, there, dict(zip(params, args)))

    def unify(self, s, t, line):
        s, t = prune(s), prune(t)
        if s is t:
            return
        if isinstance(t, TV) and not isinstance(s, TV):
            s, t = t, s
        if isinstance(s, TV):
            if s in variables(t, []):
                raise Refused(f"line {line}: a type that contains itself")
            self.lower(t, s.level)
            fields, s.ref = s.fields, t
            if s.compared:
                for v in variables(t, []):
                    v.compared = True
            if fields:
                self.has(t, fields, line)
        elif isinstance(s, Arrow) and isinstance(t, Arrow):
            self.unify(s.a, t.a, line)
            self.unify(s.b, t.b, line)
            s.eff.join(t.eff)
        elif isinstance(s, Con) and isinstance(t, Con) and s.name == t.name and len(s.args) == len(t.args):
            for a, b in zip(s.args, t.args):
                self.unify(a, b, line)
        else:
            raise Refused(f"line {line}: {shown(s)} is not {shown(t)}")

    def has(self, t, fields, line):
        """t is a record with these fields, and may have more"""
        t = prune(t)
        if isinstance(t, TV):
            for name, ty in fields.items():
                if t.fields and name in t.fields:
                    self.unify(t.fields[name], ty, line)
            t.fields = {**fields, **(t.fields or {})}
            self.unresolved.append((t, line))
            return
        labels = t.name.strip("{}").split(",") if isinstance(t, Con) else []
        for name, ty in fields.items():
            if isinstance(t, Con) and t.name == "*" and name.isdigit():
                self.unify(t.args[int(name) - 1], ty, line)
            elif name in labels:
                self.unify(t.args[labels.index(name)], ty, line)
            else:
                raise Refused(f"line {line}: {shown(t)} has no part {name}")

    def lower(self, t, level):
        for v in variables(t, []):
            v.level = min(v.level, level)

    def generalised(self, t):
        return [v for v in variables(t, []) if v.level > self.level and not v.fields and not v.compared]

    def copied(self, t, new, effects=None):
        """effects: for the first arrows of t, one after the other, a new effect each"""
        t = prune(t)
        if isinstance(t, TV):
            return new.get(t, t)
        if isinstance(t, Arrow):
            eff, *rest = effects or [t.eff]
            return Arrow(self.copied(t.a, new), self.copied(t.b, new, rest), eff)
        return Con(t.name, [self.copied(p, new) for p in t.args]) if t.args else t

    def instance(self, var, node):
        """The type of a use of var; node keeps what the scheme's variables became."""
        if isinstance(var, Constructor):
            node.inst = [TV(self.level) for _ in var.data.params]
            new = dict(zip(var.data.params, node.inst))
            result = EXN if var.data is self.exn else Con(var.data.name, node.inst) if node.inst else self.data_type(var.data)
            return Arrow(tuple_type([self.copied(f, new) for f in var.fields]), result) if var.carries else result
        if var.kind == "basis":
            var = self.copy_of(var)
            node.var = var
        node.inst = [TV(self.level) for _ in var.vars]
        if var.kind == "fun" and var.owner and var.vars:
            self.local_uses.setdefault(var, []).append(node)
        effects = None
        if var.kind == "fun":
            effects = [Effect() for _ in range(var.arity)]
            effects[-1].sources.append(var.eff)
        elif var.kind == "prim":
            effects = [Effect(), Effect()]
            if var.name in ("=", "<>", *ORDER):
                node.inst[0].compared = True
                if var.name in ORDER:
                    self.ordered.append(node.inst[0])
        return self.copied(var.ty, dict(zip(var.vars, node.inst)), effects)

    def data_type(self, data):
        return BOOL if data is self.bool else Con(data.name)

    def copy_of(self, basis):
        """[WHY] Each use of a function of the Basis such as List.map gets its own copy, because the function that it gets may raise at one use
        and not at another. sml_to_obt.py writes one constant for all copies with the same effects."""
        level, eff, current, self.level, self.current = self.level, self.eff, self.current, self.level + 1, None
        pending, self.pending = self.pending, []
        env = Env(basis.home or self.top)
        if "." in basis.name:
            env.values.update(self.top.structures[basis.name.split(".")[0]].values)
        d = copy.deepcopy(basis.decl)
        self.functions([d], env, basis)
        self.level, self.eff, self.current, self.pending = level, eff, current, pending
        self.copies.append(d)
        return d.var

    # ---- patterns ----
    def pattern(self, p, env, bound):
        """(type, pattern in the form Any, Fits, Literal, As); bound: name -> Var, the new names"""
        if p.k == "wild":
            return TV(self.level), Any()
        if p.k == "name":
            c = env.find("values", p.name)
            if isinstance(c, Constructor):
                return self.instance(c, p), Fits(c, [])
            var = bound[p.name] = Var(p.name, TV(self.level), owner=self.current)
            return var.ty, Any(var)
        if p.k == "lit":
            ty = {"number": INT, "string": STRING, "char": CHAR}[p.kind]
            return ty, Literal(p.value, ty)
        if p.k == "typed":
            ty, found = self.pattern(p.p, env, bound)
            self.unify(ty, self.type(p.t, env, self.written), p.line)
            return ty, found
        if p.k == "as":
            ty, found = self.pattern(p.p, env, bound)
            var = bound[p.name] = Var(p.name, ty, owner=self.current)
            return ty, As(var, found)
        if p.k == "tuple":
            if not p.parts:
                return UNIT, Any()
            found = [self.pattern(q, env, bound) for q in p.parts]
            return Con("*", [t for t, _ in found]), Fits(PRODUCTS[len(found)], [q for _, q in found])
        if p.k == "record":
            found = {n: self.pattern(q, env, bound) for n, q in p.fields.items()}
            if p.more:
                ty = TV(self.level)
                self.has(ty, {n: t for n, (t, _) in found.items()}, p.line)
            else:
                ty = Con("{" + ",".join(sorted(found)) + "}", [found[n][0] for n in sorted(found)])
            result = Fits(None, [])    # completed when the type is known
            result.record = (ty, {n: q for n, (_, q) in found.items()}, p.line)
            self.records.append(result)
            self.complete(result)
            return ty, result
        c = env.find("values", p.name)
        if not isinstance(c, Constructor) or not c.carries:
            raise Refused(f"line {p.line}: {p.name} is no constructor with an argument")
        ty = self.instance(c, p)
        arg, sub = self.pattern(p.p, env, bound)
        self.unify(arg, ty.a, p.line)
        if len(c.fields) == 1:
            return ty.b, Fits(c, [sub])
        whole = None
        while isinstance(sub, As):
            whole, sub = sub.var, sub.p
        if isinstance(sub, Any):
            return ty.b, Fits(c, [Any() for _ in c.fields], sub.var or whole)
        return ty.b, Fits(c, sub.subs, whole)

    def complete(self, fits):
        """The patterns for all fields of a record, once its type is known. Until then a pattern without constructor, which fits always."""
        ty, found, _ = fits.record
        ty = prune(ty)
        if isinstance(ty, Con):
            labels = ty.name.strip("{}").split(",")
            fits.c = record_constructor(labels)
            fits.subs = [found.get(n) or Any() for n in labels]

    # ---- expressions ----
    def inside(self, eff, e, env):
        old, self.eff = self.eff, eff
        ty = self.expression(e, env)
        self.eff = old
        return ty

    def known_cases(self, cases, env, patterns):
        """The cases without a constructor that is left out"""
        def fits(p):
            if p.k == "con" and isinstance(env.find("values", p.name), LeftOut):
                return False
            return all(fits(q) for v in vars(p).values() for q in (v if isinstance(v, list) else v.values() if isinstance(v, dict) else [v]) if isinstance(q, Node))
        found = [c for c in cases if all(fits(p) for p in patterns(c))]
        if not found:
            raise Refused(f"line {patterns(cases[0])[0].line}: no case is left, because a constructor is left out")
        return found

    def rules(self, rules, env, arg, result, eff):
        """Types the rules (pattern, expression) and gives [(pattern, expression)] for the translation."""
        rows = []
        for p, e in self.known_cases(rules, env, lambda rule: [rule[0]]):
            bound = {}
            ty, fits = self.pattern(p, env, bound)
            self.unify(ty, arg, p.line)
            inner = Env(env)
            inner.values.update(bound)
            self.unify(self.inside(eff, e, inner), result, e.line)
            rows.append(([fits], e))
        return rows

    def complete_match(self, rows, eff, node):
        """Sets node.complete: whether the patterns of the rows are complete, and no test of another kind is needed. If the type of a record is
        not known yet, this waits for the end of the declaration, as in Standard ML."""
        line = self.unknown_record(rows)
        if line:
            self.pending.append((rows, eff, node))
        elif exhaustive([r[0] for r in rows], len(rows[0][0])):
            node.complete = True
        else:
            eff.root().direct.add("raise")
            self.raised.append(self.match)
            node.complete = False

    def unknown_record(self, rows):
        """The line of a record pattern whose type is not known, else None"""
        def unknown(p):
            p = bare(p)
            if isinstance(p, Fits) and p.c is None:
                self.complete(p)
                if p.c is None:
                    return p.record[2]
            return next((n for q in getattr(p, "subs", []) if (n := unknown(q))), None)
        return next((n for r in rows for p in r[0] if (n := unknown(p))), None)

    def settle(self):
        """At the end of a declaration that is not inside another one"""
        pending, self.pending = self.pending, []
        for rows, eff, node in pending:
            if line := self.unknown_record(rows):
                raise Refused(f"line {line}: the type of the record is not known here; write it")
            self.complete_match(rows, eff, node)

    def expression(self, e, env):
        e.ty = getattr(self, "e_" + e.k)(e, env)
        return e.ty

    def e_lit(self, e, _):
        return {"number": INT, "string": STRING, "char": CHAR}[e.kind]

    def e_name(self, e, env):
        e.var = env.find("values", e.name)
        if e.var is None or isinstance(e.var, LeftOut):
            reason = f"{e.name} is " + (f"left out ({e.var.reason})" if e.var else "not translated")
            if not self.partial or not self.current:
                raise Refused(f"line {e.line}: {reason}")
            # [WHY] A function that needs it in one case only is of use in the others
            self.left.append(f"line {e.line}: {self.current.name} raises Fail there, {reason}")
            name = Node("name", e.line, name="Fail")
            e.k, e.e = "raise", Node("app", e.line, f=name, x=Node("lit", e.line, kind="string", value=reason))
            return self.e_raise(e, env)
        if e.var.__class__ is Var and (e.var.is_ref or e.name in ("ref", "!", ":=")) and e is not self.reference:
            raise Refused(f"line {e.line}: a reference that is passed on as a value ({e.name})")
        if isinstance(e.var, Constructor) and e.var.data is self.exn:
            self.raised.append(e.var)
        return self.instance(e.var, e)

    def e_app(self, e, env):
        if e.f.k == "name" and e.f.name in ("!", ":=") and env.find("values", e.f.name).kind == "prim":
            ref = e.x if e.f.name == "!" else e.x.parts[0] if e.x.k == "tuple" and len(e.x.parts) == 2 else e
            var = ref.k == "name" and env.find("values", ref.name)
            if not isinstance(var, Var) or not var.is_ref:
                raise Refused(f"line {e.line}: {e.f.name} of something else than a variable from `val x = ref e`")
            self.reference = ref
            content = self.expression(ref, env).args[0]
            self.reference = None
            self.eff.root().direct.add(("r" if e.f.name == "!" else "w", var))
            if e.f.name == "!":
                return content
            self.unify(self.expression(e.x.parts[1], env), content, e.line)
            return UNIT
        f = prune(self.expression(e.f, env))
        x = self.expression(e.x, env)
        if not isinstance(f, Arrow):
            new = Arrow(TV(self.level), TV(self.level))
            self.unify(f, new, e.line)
            f = new
        self.unify(x, f.a, e.line)
        self.eff.root().sources.append(f.eff)
        return f.b

    def e_tuple(self, e, env):
        return tuple_type([self.expression(p, env) for p in e.parts])

    def e_record(self, e, env):
        found = {n: self.expression(p, env) for n, p in e.fields.items()}
        return Con("{" + ",".join(sorted(found)) + "}", [found[n] for n in sorted(found)])

    def e_select(self, e, _):
        record, result = TV(self.level), TV(self.level)
        self.has(record, {e.label: result}, e.line)
        return Arrow(record, result)

    def e_typed(self, e, env):
        ty = self.expression(e.e, env)
        self.unify(ty, self.type(e.t, env, self.written), e.line)
        return ty

    def e_if(self, e, env):
        self.unify(self.expression(e.c, env), BOOL, e.line)
        ty = self.expression(e.a, env)
        self.unify(self.expression(e.b, env), ty, e.b.line)
        return ty

    def e_andalso(self, e, env):
        self.unify(self.expression(e.a, env), BOOL, e.line)
        self.unify(self.expression(e.b, env), BOOL, e.line)
        return BOOL

    e_orelse = e_andalso

    def e_raise(self, e, env):
        self.unify(self.expression(e.e, env), EXN, e.line)
        self.eff.root().direct.add("raise")
        return TV(self.level)

    def e_case(self, e, env):
        arg, result = self.expression(e.e, env), TV(self.level)
        e.rows = self.rules(e.rules, env, arg, result, self.eff)
        self.complete_match(e.rows, self.eff, e)
        return result

    def e_fn(self, e, env):
        arg, result, e.eff = TV(self.level), TV(self.level), Effect()
        e.rows = self.rules(e.rules, env, arg, result, e.eff)
        self.complete_match(e.rows, e.eff, e)
        return Arrow(arg, result, e.eff)

    def e_handle(self, e, env):
        e.eff = Effect()
        ty = self.inside(e.eff, e.e, env)
        e.rows = self.rules(e.rules, env, EXN, ty, self.eff)
        e.complete = exhaustive([r[0] for r in e.rows], 1)
        (self.eff.root().quiet if e.complete else self.eff.root().sources).append(e.eff)
        return ty

    def e_let(self, e, env):
        inner = Env(env)
        self.declarations(e.decls, inner, inner)
        return self.expression(e.e, inner)

    # ---- declarations ----
    def functions(self, functions, env, basis=None):
        self.level += 1
        written, old = {}, getattr(self, "written", {})
        self.written = {**old}
        for f in functions:
            arity = len(f.clauses[0][0])
            f.eff, f.args, f.result = Effect(), [TV(self.level) for _ in range(arity)], TV(self.level)
            ty = Arrow(f.args[-1], f.result, f.eff)
            for a in reversed(f.args[:-1]):
                ty = Arrow(a, ty)
            f.var = Var(f.name, ty, "fun", arity=arity, eff=f.eff, decl=f, basis=basis, owner=self.current)
            env.values[f.name] = f.var
        for f in functions:
            old_current, self.current = self.current, f.var
            f.rows = []
            for patterns, e in self.known_cases(f.clauses, env, lambda clause: clause[0]):
                bound, fits = {}, []
                for p, a in zip(patterns, f.args):
                    ty, q = self.pattern(p, env, bound)
                    self.unify(ty, a, p.line)
                    fits.append(q)
                inner = Env(env)
                inner.values.update(bound)
                self.unify(self.inside(f.eff, e, inner), f.result, e.line)
                f.rows.append((fits, e))
            self.complete_match(f.rows, f.eff, f)
            self.current = old_current
        self.written = old
        self.level -= 1
        if not self.current:
            self.settle()
        for f in functions:
            f.var.vars = self.generalised(f.var.ty)

    def for_one_type(self):
        """A local function that could take any type, but is used for one type only, becomes a function for this type.
        [WHY] Standard ML gives a function one type inside its own group `fun ... and ...`, so the compiled program could not call it there for a type."""
        for var, nodes in self.local_uses.items():
            for i in reversed(range(len(var.vars))):
                found = [prune(n.inst[i]) for n in nodes]
                if isinstance(found[0], Con) and all(alike(t, found[0]) for t in found):
                    var.vars.pop(i).ref = found[0]
                    for n in nodes:
                        n.inst.pop(i)

    records, ordered, pending = [], [], []

    def declarations(self, decls, env, shown_env):
        """env: where the names are looked up; shown_env: where the new ones go, env itself or a part of it"""
        for d in decls:
            here = Env(env) if env is not shown_env else env
            if self.partial and not self.current and d.k not in ("structure", "local"):
                before = self.level, self.eff, dict(getattr(self, "written", {}))
                try:
                    getattr(self, "d_" + d.k)(d, here)
                except Refused as refused:
                    (self.level, self.eff, self.written), self.current, self.reference, self.pending = before, None, None, []
                    self.leave_out(d, here, str(refused))
            else:
                getattr(self, "d_" + d.k)(d, here)
            if here is not env:
                env.add(here)
                shown_env.add(here)

    def leave_out(self, d, env, reason):
        """[WHY] A program needs a small part of the files that it loads, so what only the rest uses may be untranslatable."""
        def names(p):
            found = [p.name] if p.k in ("name", "as") else []
            for q in [getattr(p, "p", None), *getattr(p, "parts", []), *getattr(p, "fields", {}).values()]:
                found += names(q) if q else []
            return found
        if d.k in ("fun", "val"):
            for name in [f.name for f in d.functions] if d.k == "fun" else names(d.p):
                env.values[name] = LeftOut(reason)
                self.left.append(f"{name}: {reason}")
        else:
            self.left.append(f"{d.k}: {reason}")
        d.k = "left"

    def d_val(self, d, env):
        self.written = getattr(self, "written", {})
        self.level += 1
        bound, d.eff = {}, self.eff if self.current or self.level > 1 and self.eff_is_local else Effect()
        d.made = d.e.k == "app" and d.e.f.k == "name" and d.e.f.name == "ref"
        if d.made:
            ty = Con("ref", [self.inside(d.eff, d.e.x, env)])
        else:
            ty = self.inside(d.eff, d.e, env)
        e = d.e
        while e.k == "typed":
            e = e.e
        if d.p.k == "name" and e.k in ("name", "fn") and isinstance(prune(ty), Arrow) and not isinstance(env.find("values", d.p.name), Constructor):
            # a function without its argument, such as val v = Free: it gets one, and is a function like the others
            self.level -= 1
            x = Node("name", d.line, name="x")
            clauses = [([p], b) for p, b in e.rules] if e.k == "fn" else [([x], Node("app", d.line, f=d.e, x=x))]
            d.k, d.functions = "fun", [Node("function", d.line, name=d.p.name, clauses=clauses)]
            return self.functions(d.functions, env)
        made = d.p.p if d.p.k == "typed" else d.p
        p, d.fits = self.pattern(d.p, env, bound)
        if d.made:
            if made.k != "name":
                raise Refused(f"line {d.line}: a reference without a name")
            bound[made.name].is_ref = True
            if self.current or self.level > 1:
                self.eff.root().own.add(bound[made.name])
        self.unify(p, ty, d.line)
        self.level -= 1
        d.rows = [([d.fits], None)]
        self.complete_match(d.rows, d.eff, d)
        value = d.e.k in ("name", "fn", "lit") or isinstance(d.fits, Any) and d.e.k == "typed" and d.e.e.k in ("name", "fn")
        for var in bound.values():
            var.vars = self.generalised(var.ty) if value else []
            if not value:
                self.lower(var.ty, self.level)
        if not self.current:
            for var in bound.values():
                var.kind = "val"
        env.values.update(bound)

    eff_is_local = False

    def d_fun(self, d, env):
        """A function with `=` at any type is typed again for each of its uses, as the functions of the Basis: a theory file has no `=` for any type."""
        single = len(d.functions) == 1 and not self.current
        fresh, home = (copy.deepcopy(d.functions[0]), self.frozen(env)) if single else (None, None)
        self.functions(d.functions, env)
        if single and any(v.compared and v.level > self.level for v in variables(d.functions[0].var.ty, [])):
            f = d.functions[0]
            env.values[f.name] = Var(f.name, None, "basis", decl=fresh, home=home)
            d.k = "left"

    def d_type(self, d, env):
        for t in d.types + d.abbreviations:
            if t.t.k == "record":
                self.record_names["{" + ",".join(sorted(t.t.fields)) + "}"] = t.name
            env.types[t.name] = ("abbreviation", [p.strip("'") for p in t.params], t.t, self.frozen(env))

    @staticmethod
    def frozen(env):
        result = Env(env.parent)
        result.add(env)
        return result

    def d_datatype(self, d, env):
        d.data = []
        for t in d.types:
            name = t.name
            while name in self.names:
                name += "1"
            self.names.add(name)
            data = Data(name, [TV(0, p.strip("'")) for p in t.params], d.comment)
            d.data.append(data)
            env.types[t.name] = ("data", data, Con(name))
        for t in d.abbreviations:
            env.types[t.name] = ("abbreviation", [p.strip("'") for p in t.params], t.t, env)
        for t, data in zip(d.types, d.data):
            for name, of in t.constructors:
                params = {p.name: p for p in data.params}
                if self.partial and of and self.has_reference(of):
                    # [WHY] A program that never makes such a value is the same without the constructor: making one raises Fail (e_name), and
                    # its cases are left out (known_cases).
                    env.values[name] = LeftOut(f"line {d.line}: a constructor that holds a reference")
                    self.left.append(f"the constructor {name}, which holds a reference")
                    continue
                fields = [] if of is None else [self.type(p, env, params) for p in (of.parts if of.k == "product" else [of])]
                env.values[name] = Constructor(name, data, fields, of is not None)

    @staticmethod
    def has_reference(t):
        return t.k == "con" and t.name == "ref" or any(Inference.has_reference(p) for v in vars(t).values() for p in (v if isinstance(v, list) else [v]) if isinstance(p, Node))

    names = {"int", "string", "char", "bool", "unit", "exn", "list", "option", "order"}

    def d_exception(self, d, env):
        fields = [] if d.t is None else [self.type(p, env, {}) for p in (d.t.parts if d.t.k == "product" else [d.t])]
        env.values[d.name] = Constructor(d.name, self.exn, fields, d.t is not None)

    def d_same_exception(self, d, env):
        other = env.find("values", d.other)
        if not isinstance(other, Constructor):
            raise Refused(f"line {d.line}: the exception {d.other} is not translated")
        env.values[d.name], d.k = other, "left"

    def d_functor(self, d, env):
        raise Refused(f"line {d.line}: a functor, {d.name}")

    def d_open(self, d, env):
        for name in d.names:
            found = env.find("structures", name)
            if not found:
                raise Refused(f"line {d.line}: the structure {name} is not translated")
            env.add(found)

    def d_local(self, d, env):
        hidden = Env(env)
        self.declarations(d.hidden, hidden, hidden)
        self.declarations(d.shown, hidden, env)

    def d_structure(self, d, env):
        if d.decls is None:
            env.structures[d.name] = env.find("structures", d.alias) or Env()
            return
        inner = Env(env)
        self.declarations(d.decls, inner, inner)
        env.structures[d.name] = inner

    @staticmethod
    def defines_main(decls):
        return any(d.k == "fun" and any(f.name == "main" for f in d.functions) or
                   d.k in ("structure", "local") and Inference.defines_main((d.decls or []) if d.k == "structure" else d.shown) for d in decls)

    def run(self, texts):
        env = Env(self.top)
        decls = [d for text in texts for d in program(text)]
        self.partial = self.defines_main(decls)
        self.declarations(decls, env, env)
        for t in self.ordered:
            if isinstance(prune(t), TV):
                prune(t).ref = INT
        self.for_one_type()
        for t, line in self.unresolved:
            t = prune(t)
            if isinstance(t, TV) and self.partial:
                # [WHY] It comes from a name that is left out, so the program raises Fail before it has such a record: these fields are enough.
                labels = sorted(t.fields)
                t.ref = Con("{" + ",".join(labels) + "}", [t.fields[n] for n in labels])
            elif isinstance(t, TV):
                raise Refused(f"line {line}: the type of the record is not known; write it")
        return decls


RECORDS = {}


def record_constructor(labels):
    key = ",".join(labels)
    if key not in RECORDS:
        data = Data("{" + key + "}", [TV(0) for _ in labels])
        RECORDS[key] = Constructor("record_" + "_".join(labels), data, data.params, True)
    return RECORDS[key]
