#!/usr/bin/env python3
"""Generate program/mktd1/pedestal/codec.ML from the datatypes of program/mktd1/pedestal/typetheory.ML.

For every ground type reachable from ROOTS this writes an encoder to Sexp.t and a
decoder back (program/mktd1/pedestal/sexp.ML). The encoding is injective, so

    Sexp.compareBy enc        a strict total syntactic order on that type,
    Sexp.toString o enc       its canonical text (save),
    dec o Sexp.fromString     loading it back (load, rejects anything else).

[WHY monomorphisation] The AST is not uniform: 'a sion contains 'a sion expre sion
(EAnti, EEval), and one fun-group in SML (and CakeML) is monomorphic. So one function
is generated per ground type, and types whose metalevel exceeds MAX_EXPRE get an
encoder and decoder that raise Sexp.Codec (no value of them exists in the library).

[WHY generated] Define, then generate: adding a constructor to typetheory.ML needs only
`python3 tools/gen_codec.py`; `--check` fails when codec.ML is out of date.

Usage: python3 tools/gen_codec.py [--check]
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "program/mktd1/pedestal/typetheory.ML"
OUT = ROOT / "program/mktd1/pedestal/codec.ML"

# Ground types that get a codec, written as SML types. Everything they reach gets one too.
ROOTS = [
    "Prf", "Prf_Expre sion", "Stmt_Expre sion", "Theory_Expre sion", "Ctx",
    "Truth_Expre sion", "Truth_Expre sion expre sion",
    "Class_Expre sion", "Large_Obj_Expre sion", "Large_Term_Expre sion",
    "Small_Obj_Expre sion", "Small_Term_Expre sion", "Huge_Col_Expre sion",
    "Small_Col_Expre sion", "TyPredicate_t",
    "Truth_Expre sion UnorderedList_t",
    "Truth_Expre erpxE_UnorderedList_Expre sion",
]
# Highest number of `expre` in a ground type that is encoded; deeper ones raise.
MAX_EXPRE = 3
# Datatypes whose values must be in canonical (sorted) form; the decoder checks it with
# the named function of program/mktd1/pedestal/unordered_list.ML, given the element order.
CANONICAL = {
    "UnorderedList_t": "UnorderedList.check",
    "erpxE_UnorderedList_Expre": "UnorderedList.checkExpre",
}
BASE = {"string", "char", "bool", "int"}


def strip_comments(s):
    out, depth, i = [], 0, 0
    while i < len(s):
        if s.startswith("(*", i):
            depth, i = depth + 1, i + 2
        elif depth and s.startswith("*)", i):
            depth, i = depth - 1, i + 2
        else:
            if not depth:
                out.append(s[i])
            i += 1
    return "".join(out)


TOKEN = re.compile(r"\s*('?[A-Za-z_][A-Za-z0-9_']*|[(),*{}:=|;]|->|\S)")


def tokenize(s):
    toks, i = [], 0
    while i < len(s):
        m = TOKEN.match(s, i)
        if not m:
            break
        toks.append(m.group(1))
        i = m.end()
    return toks


# Types: ("var", name) | ("app", con, [args]) | ("tuple", [ts]) | ("record", [(lab, t)])
class TypeParser:
    def __init__(self, toks, i=0):
        self.t, self.i = toks, i

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def eat(self, x=None):
        tok = self.peek()
        if x is not None and tok != x:
            raise SyntaxError(f"expected {x!r}, got {tok!r} near {' '.join(self.t[self.i-5:self.i+5])}")
        self.i += 1
        return tok

    def ty(self):
        parts = [self.ty1()]
        while self.peek() == "*":
            self.eat()
            parts.append(self.ty1())
        if self.peek() == "->":
            raise SyntaxError("function type")
        return parts[0] if len(parts) == 1 else ("tuple", parts)

    def is_tycon(self, tok):
        return tok is not None and re.match(r"[A-Za-z_][A-Za-z0-9_']*$", tok) and tok not in (
            "of", "and", "datatype", "type", "fun", "val")

    def ty1(self):
        args = self.atom()
        while self.is_tycon(self.peek()):
            args = [("app", self.eat(), args)]
        if len(args) != 1:
            raise SyntaxError("type sequence without constructor")
        return args[0]

    def atom(self):
        tok = self.peek()
        if tok == "(":
            self.eat()
            ts = [self.ty()]
            while self.peek() == ",":
                self.eat()
                ts.append(self.ty())
            self.eat(")")
            return ts
        if tok == "{":
            self.eat()
            fields = []
            while self.peek() != "}":
                lab = self.eat()
                self.eat(":")
                fields.append((lab, self.ty()))
                if self.peek() == ",":
                    self.eat()
            self.eat("}")
            return [("record", sorted(fields))]
        if tok.startswith("'"):
            return [("var", self.eat())]
        if self.is_tycon(tok):
            return [("app", self.eat(), [])]
        raise SyntaxError(f"unexpected {tok!r}")


def parse_decls(text):
    """Return {tycon: ("data", params, [(ctor, type|None)]) | ("abbrev", params, type|exc)}."""
    toks = tokenize(text)
    decls, i = {}, 0

    def tyvars(i):
        if toks[i] == "(":
            j, vs = i + 1, []
            while toks[j] != ")":
                if toks[j] != ",":
                    vs.append(toks[j])
                j += 1
            return vs, j + 1
        if toks[i].startswith("'"):
            return [toks[i]], i + 1
        return [], i

    while i < len(toks):
        if toks[i] == "datatype":
            i += 1
            while True:
                params, i = tyvars(i)
                name = toks[i]
                i += 1
                assert toks[i] == "=", (name, toks[i:i + 5])
                i += 1
                ctors = []
                while True:
                    cname = toks[i]
                    i += 1
                    arg = None
                    if toks[i] == "of":
                        p = TypeParser(toks, i + 1)
                        arg = p.ty()
                        i = p.i
                    ctors.append((cname, arg))
                    if toks[i] == "|":
                        i += 1
                        continue
                    break
                decls[name] = ("data", params, ctors)
                if toks[i] == "and":
                    i += 1
                    continue
                break
        elif toks[i] == "type":
            params, j = tyvars(i + 1)
            name = toks[j]
            p = TypeParser(toks, j + 2)
            try:
                decls[name] = ("abbrev", params, p.ty())
            except SyntaxError as e:
                decls[name] = ("abbrev", params, e)
            i = j + 1
        else:
            i += 1
    return decls


def subst(t, env):
    k = t[0]
    if k == "var":
        return env[t[1]]
    if k == "app":
        return ("app", t[1], [subst(a, env) for a in t[2]])
    if k == "tuple":
        return ("tuple", [subst(a, env) for a in t[1]])
    return ("record", [(l, subst(a, env)) for l, a in t[1]])


def sml(t):
    """The SML spelling of a ground type."""
    k = t[0]
    if k == "app":
        args = t[2]
        if not args:
            return t[1]
        if len(args) == 1:
            a = sml(args[0])
            return f"{a} {t[1]}" if args[0][0] == "app" else f"({a}) {t[1]}"
        return "(" + ", ".join(sml(a) for a in args) + ") " + t[1]
    if k == "tuple":
        return "(" + " * ".join(sml(a) for a in t[1]) + ")"
    return "{" + ", ".join(f"{l} : {sml(a)}" for l, a in t[1]) + "}"


def key(t):
    return repr(t)


def expre_depth(t):
    k = t[0]
    if k == "app":
        return (t[1] == "expre") + max([expre_depth(a) for a in t[2]], default=0)
    if k == "tuple":
        return max(expre_depth(a) for a in t[1])
    return max(expre_depth(a) for _, a in t[1])


class Gen:
    def __init__(self, decls):
        self.decls = decls
        self.names = {}      # key -> function suffix
        self.order = []      # ground types in discovery order
        self.used = set()

    def expand(self, t):
        """Unfold type abbreviations at the head."""
        while t[0] == "app" and t[1] in self.decls and self.decls[t[1]][0] == "abbrev":
            _, params, body = self.decls[t[1]]
            if isinstance(body, Exception):
                raise SyntaxError(f"type {t[1]} is not encodable: {body}")
            t = subst(body, dict(zip(params, t[2])))
        return t

    def suffix(self, t):
        if t[0] == "app" and len(t[2]) <= 1:
            inner = self.suffix(t[2][0]) if t[2] else None
            if inner is not None:
                return f"{inner}_{t[1]}" if t[2] else t[1]
            return None if t[2] else t[1]
        return None

    def name(self, t):
        t = self.expand(t)
        k = key(t)
        if k not in self.names:
            s = self.suffix(t)
            if s is None or s in self.used:
                s = f"t{len(self.order)}"
            self.used.add(s)
            self.names[k] = s
            self.order.append(t)
        return self.names[k]

    def ctors(self, t):
        con, args = t[1], t[2]
        if con not in self.decls:
            raise SyntaxError(f"unknown type constructor {con}")
        _, params, ctors = self.decls[con]
        env = dict(zip(params, args))
        return [(c, None if a is None else subst(a, env)) for c, a in ctors]

    # Code for one component: an expression encoding variable v of type t, and the
    # inverse; tuples and records inline into the constructor node.
    def fields(self, t):
        t = self.expand(t)
        if t[0] == "tuple":
            return t[1]
        return [t]

    def enc_expr(self, t, v):
        t = self.expand(t)
        if t[0] == "app" and t[1] in BASE and not t[2]:
            return f"Sexp.{t[1]} {v}"
        if t[0] == "app" and t[1] == "list":
            return f"Sexp.list (fn y => {self.enc_expr(t[2][0], 'y')}) {v}"
        if t[0] == "app" and t[1] == "option":
            return f"Sexp.option (fn y => {self.enc_expr(t[2][0], 'y')}) {v}"
        return f"enc_{self.name(t)} {v}"

    def dec_expr(self, t, v):
        t = self.expand(t)
        if t[0] == "app" and t[1] in BASE and not t[2]:
            return f"Sexp.to_{t[1]} {v}"
        if t[0] == "app" and t[1] == "list":
            return f"Sexp.to_list (fn y => {self.dec_expr(t[2][0], 'y')}) {v}"
        if t[0] == "app" and t[1] == "option":
            return f"Sexp.to_option (fn y => {self.dec_expr(t[2][0], 'y')}) {v}"
        return f"dec_{self.name(t)} {v}"

    def functions(self, t):
        n, ty = self.names[key(t)], sml(t)
        if expre_depth(t) > MAX_EXPRE:
            msg = f'"metalevel above {MAX_EXPRE}"'
            return ([f"and enc_{n} (_ : {ty}) : Sexp.t = raise Sexp.Codec {msg}"],
                    [f"and dec_{n} (_ : Sexp.t) : {ty} = raise Sexp.Codec {msg}"])
        if t[0] == "tuple" or t[0] == "record":
            items = t[1] if t[0] == "tuple" else [a for _, a in t[1]]
            vs = [f"a{i}" for i in range(len(items))]
            if t[0] == "tuple":
                pat = "(" + ", ".join(vs) + ")"
                tag = "tuple"
            else:
                pat = "{" + ", ".join(f"{l} = a{i}" for i, (l, _) in enumerate(t[1])) + "}"
                tag = "record"
            enc = [f"and enc_{n} ({pat} : {ty}) : Sexp.t =",
                   f'  Sexp.SNode ("{tag}", [' + ", ".join(self.enc_expr(a, v) for a, v in zip(items, vs)) + "])"]
            if t[0] == "record":
                body = "{" + ", ".join(f"{l} = {self.dec_expr(a, f'a{i}')}" for i, (l, a) in enumerate(t[1])) + "}"
            else:
                body = "(" + ", ".join(self.dec_expr(a, v) for a, v in zip(items, vs)) + ")"
            dec = [f"and dec_{n} (s : Sexp.t) : {ty} = (case s of",
                   f'    Sexp.SNode ("{tag}", [' + ", ".join(vs) + f"]) => {body}",
                   f'  | _ => raise Sexp.Codec "{n}")']
            return enc, dec
        enc = [f"and enc_{n} (x : {ty}) : Sexp.t = (case x of"]
        dec = [f"and dec_{n} (s : Sexp.t) : {ty} ="]
        check = CANONICAL.get(t[1])
        dec.append("  (case s of" if not check else
                   f"  {check} (Sexp.compareBy enc_{self.name(self.element(t))}) (case s of")
        for j, (c, a) in enumerate(self.ctors(t)):
            bar = " " if j == 0 else "|"
            if a is None:
                enc.append(f'  {bar} {c} => Sexp.SNode ("{c}", [])')
                dec.append(f'  {bar} Sexp.SNode ("{c}", []) => {c}')
                continue
            fs = self.fields(a)
            vs = [f"a{i}" for i in range(len(fs))]
            argpat = vs[0] if len(vs) == 1 else "(" + ", ".join(vs) + ")"
            enc.append(f'  {bar} {c} {argpat} => Sexp.SNode ("{c}", ['
                       + ", ".join(self.enc_expr(f, v) for f, v in zip(fs, vs)) + "])")
            args = ", ".join(self.dec_expr(f, v) for f, v in zip(fs, vs))
            dec.append(f'  {bar} Sexp.SNode ("{c}", [' + ", ".join(vs) + f"]) => {c} "
                       + (f"({args})" if len(vs) > 1 or " " in args else args))
        enc[-1] += ")"
        dec.append(f'  | _ => raise Sexp.Codec "{n}")')
        return enc, dec

    def element(self, t):
        """The element type of a CANONICAL datatype instance."""
        a = t[2][0]
        return a if t[1] == "UnorderedList_t" else ("app", "sion", [a])


def main():
    text = strip_comments(SRC.read_text())
    text = text[:re.search(r"(?<![A-Za-z_])signature\b", text).start()]
    decls = parse_decls(text)
    g = Gen(decls)
    roots = []
    for r in ROOTS:
        roots.append(g.name(TypeParser(tokenize(r)).ty()))
    enc_all, dec_all, i = [], [], 0
    while i < len(g.order):
        e, d = g.functions(g.order[i])
        enc_all += e
        dec_all += d
        i += 1
    funs = enc_all + dec_all
    funs[0] = "fun" + funs[0][3:]
    out = [
        "(** GENERATED by tools/gen_codec.py from mktd1/pedestal/typetheory.ML; do not edit.",
        "    Canonical encoder enc_T : T -> Sexp.t and decoder dec_T : Sexp.t -> T for",
        "    every ground type T reachable from the roots; see mktd1/pedestal/codec.ML.dev.md. **)",
        "",
        "structure Codec = struct",
        "",
    ] + ["  " + l for l in funs] + [
        "",
        "end;",
        "",
    ]
    result = "\n".join(out)
    if "--check" in sys.argv:
        if not OUT.exists() or OUT.read_text() != result:
            print(f"{OUT.relative_to(ROOT)} is out of date: run python3 tools/gen_codec.py")
            return 1
        print(f"{OUT.relative_to(ROOT)} up to date ({len(g.order)} ground types)")
        return 0
    OUT.write_text(result)
    print(f"wrote {OUT.relative_to(ROOT)}: {len(g.order)} ground types, roots {', '.join(roots)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
