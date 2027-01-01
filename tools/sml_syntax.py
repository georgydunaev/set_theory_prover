"""Reads the part of Standard ML that tools/sml_to_obt.py translates, as a tree of `Node`.

`while` is refused here; real numbers and words count as names that are not translated. Signatures are skipped: they only hide names. The operators have the fixity of the Basis."""
import re


class Refused(Exception):
    """A program that is not translated, with the reason."""


class Node:
    """k: the kind; the other attributes depend on it."""

    def __init__(self, k, line, **parts):
        self.k, self.line = k, line
        self.__dict__.update(parts)

    def __repr__(self):
        return f"{self.k}({', '.join(f'{n}={v!r}' for n, v in self.__dict__.items() if n not in ('k', 'line'))})"


TOKEN = re.compile(r"""(?P<space>\s+)|(?P<comment>\(\*)|(?P<string>\#?"(?:[^"\\]|\\\s+\\|\\\^.|\\\d{3}|\\.)*")|(?P<real>~?\d+\.\d+|0w\d+)|(?P<number>~?\d+)
  |(?P<name>[A-Za-z][\w']*(?:\.[A-Za-z][\w']*)*(?:\.[!%&$\#+\-/:<=>?@\\~`^|*]+)?)|(?P<tyvar>''?[A-Za-z][\w']*)
  |(?P<sign>\.\.\.|[()\[\]{},;_]|[!%&$\#+\-/:<=>?@\\~`^|*]+)""", re.X)
KEYWORDS = set("""abstype and andalso as case datatype do else end exception fn fun functor handle if in include infix infixr let local
nonfix of op open orelse raise rec sharing sig signature struct structure then type val where while with withtype""".split())
INFIX = {"*": (7, 0), "/": (7, 0), "div": (7, 0), "mod": (7, 0), "+": (6, 0), "-": (6, 0), "^": (6, 0), "::": (5, 1), "@": (5, 1),
         "=": (4, 0), "<>": (4, 0), "<": (4, 0), ">": (4, 0), "<=": (4, 0), ">=": (4, 0), ":=": (3, 0), "o": (3, 0), "before": (0, 0)}
ESCAPES = {"n": "\n", "t": "\t", "a": "\a", "b": "\b", "v": "\v", "f": "\f", "r": "\r", '"': '"', "\\": "\\"}


def unescape(text):
    def one(m):
        code = m[1]
        return "" if code[0].isspace() else chr(ord(code[1]) - 64) if code[0] == "^" else chr(int(code)) if code.isdigit() else ESCAPES[code]
    return re.sub(r"\\(\s+(?=\\)|\^.|\d{3}|.)(?:(?<=\s)\\)?", one, text)


def tokens(text):
    """(kind, text, line, comments before it)"""
    found, at, line, comments = [], 0, 1, []
    while at < len(text):
        m = TOKEN.match(text, at)
        if not m:
            raise Refused(f"line {line}: the sign {text[at]!r}")
        kind, piece, end = m.lastgroup, m[0], m.end()
        if kind == "comment":
            depth = 0
            for mark in re.compile(r"\(\*|\*\)").finditer(text, at):
                depth += 1 if mark[0] == "(*" else -1
                if not depth:
                    end = mark.end()
                    break
            piece = text[at:end]
            comments.append(piece)
        elif kind != "space":
            if kind == "string":
                kind, value = ("char", unescape(piece[2:-1])) if piece[0] == "#" else ("string", unescape(piece[1:-1]))
            else:
                kind, value = "name" if kind == "real" else kind, piece    # a name that is not translated
                if kind == "name" and piece in KEYWORDS or kind == "sign" and piece in ("=", "|", "=>", "->", ":", ":>", "...", "#", "(", ")", "[", "]", "{", "}", ",", ";", "_"):
                    kind = "word"
            found.append((kind, value, line, comments))
            comments = []
        line += piece.count("\n")
        at = end
    return found + [("end", "", line, comments)] * 3


class Parser:
    def __init__(self, text):
        self.toks, self.i, self.infixes = tokens(text), 0, dict(INFIX)

    def at(self, *words, ahead=0):
        kind, value, *_ = self.toks[self.i + ahead]
        return kind == "word" and value in words

    @property
    def line(self):
        return self.toks[self.i][2]

    def fail(self, wanted):
        raise Refused(f"line {self.line}: {wanted} instead of {self.toks[self.i][1] or 'the end'}")

    def next(self):
        self.i += 1
        return self.toks[self.i - 1][1]

    def take(self, word):
        if self.at(word):
            self.i += 1
            return True
        return False

    def expect(self, word):
        if not self.take(word):
            self.fail(word)

    def is_name(self, ahead=0):
        kind, value, *_ = self.toks[self.i + ahead]
        return kind in ("name", "sign")

    def name(self):
        if not self.is_name():
            self.fail("a name")
        return self.next()

    # ---- types ----
    def type(self):
        left = self.product()
        return Node("arrow", left.line, a=left, b=self.type()) if self.take("->") else left

    def product(self):
        parts = [self.applied_type()]
        while self.toks[self.i][:2] == ("sign", "*"):
            self.i += 1
            parts.append(self.applied_type())
        return parts[0] if len(parts) == 1 else Node("product", parts[0].line, parts=parts)

    def applied_type(self):
        line, kind = self.line, self.toks[self.i][0]
        if kind == "tyvar":
            args = [Node("tyvar", line, name=self.next())]
        elif self.take("("):
            args = [self.type()]
            while self.take(","):
                args.append(self.type())
            self.expect(")")
        elif self.take("{"):
            fields = {}
            while not self.take("}"):
                label = self.next()
                self.expect(":")
                fields[label] = self.type()
                self.take(",")
            args = [Node("record", line, fields=fields)]
        else:
            args = [Node("con", line, name=self.name(), args=[])]
        while self.toks[self.i][0] == "name":
            name = self.next()
            if name == "Array.array":    # a reference to a vector, as in `array_call`
                name, args = "ref", [Node("con", line, name="vector", args=args)]
            args = [Node("con", line, name=name, args=args)]
        if len(args) != 1:
            self.fail("a type constructor")
        return args[0]

    # ---- patterns ----
    def pattern(self):
        line = self.line
        if self.toks[self.i][0] == "name" and self.at("as", ahead=1):
            name = self.next()
            self.next()
            return Node("as", line, name=name, p=self.pattern())
        left = self.pattern_cons()
        while self.take(":"):
            left = Node("typed", line, p=left, t=self.type())
        return left

    def pattern_cons(self):
        line = self.line
        if self.is_name() and self.atomic_pattern_begins(1) and self.toks[self.i][1] not in self.infixes:
            name = self.next()
            left = Node("con", line, name=name, p=self.atomic_pattern())
        else:
            left = self.atomic_pattern()
        if self.toks[self.i][:2] == ("sign", "::"):
            self.next()
            return Node("con", line, name="::", p=Node("tuple", line, parts=[left, self.pattern_cons()]))
        return left

    def atomic_pattern_begins(self, ahead=0):
        kind, value, *_ = self.toks[self.i + ahead]
        return kind in ("number", "string", "char") or kind == "name" and value not in self.infixes or kind == "word" and value in ("(", "[", "{", "_", "op")

    def atomic_pattern(self):
        line, (kind, value, *_) = self.line, self.toks[self.i]
        if kind in ("number", "string", "char"):
            self.i += 1
            return Node("lit", line, kind=kind, value=value)
        if self.take("_"):
            return Node("wild", line)
        if self.take("("):
            parts = self.many(self.pattern, ")")
            return parts[0] if len(parts) == 1 else Node("tuple", line, parts=parts)
        if self.take("["):
            result = Node("name", line, name="nil")
            for p in reversed(self.many(self.pattern, "]")):
                result = Node("con", line, name="::", p=Node("tuple", line, parts=[p, result]))
            return result
        if self.take("{"):
            fields, more = {}, False
            while not self.take("}"):
                if self.take("..."):
                    more = True
                    continue
                label = self.next()
                fields[label] = self.pattern() if self.take("=") else Node("name", line, name=label)
                if self.take(":"):
                    fields[label] = Node("typed", line, p=fields[label], t=self.type())
                self.take(",")
            return Node("record", line, fields=fields, more=more)
        self.take("op")
        return Node("name", line, name=self.name())

    def many(self, item, end):
        parts = []
        while not self.take(end):
            parts.append(item())
            if not self.at(end):
                self.expect(",")
        return parts

    # ---- expressions ----
    def expression(self):
        line = self.line
        if self.take("raise"):
            return Node("raise", line, e=self.expression())
        if self.take("if"):
            c = self.expression()
            self.expect("then")
            a = self.expression()
            self.expect("else")
            return Node("if", line, c=c, a=a, b=self.expression())
        if self.take("case"):
            e = self.expression()
            self.expect("of")
            return Node("case", line, e=e, rules=self.rules())
        if self.take("fn"):
            return Node("fn", line, rules=self.rules())
        if self.at("while"):
            self.fail("an expression without `while`")
        left = self.or_()
        while self.take("handle"):
            left = Node("handle", line, e=left, rules=self.rules())
        return left

    def rules(self):
        self.take("|")
        rules = []
        while True:
            p = self.pattern()
            self.expect("=>")
            rules.append((p, self.expression()))
            if not self.take("|"):
                return rules

    def or_(self):
        left = self.and_()
        while self.take("orelse"):
            left = Node("orelse", left.line, a=left, b=self.and_())
        return left

    def and_(self):
        left = self.typed()
        while self.take("andalso"):
            left = Node("andalso", left.line, a=left, b=self.typed())
        return left

    def typed(self):
        left = self.infix(0)
        while self.take(":"):
            left = Node("typed", left.line, e=left, t=self.type())
        return left

    def operator(self):
        kind, value, *_ = self.toks[self.i]
        return value if (kind in ("name", "sign") or (kind, value) == ("word", "=")) and value in self.infixes else None

    def infix(self, level):
        if self.at("raise", "if", "case", "fn"):
            return self.expression()
        left = self.application()
        while (op := self.operator()) and self.infixes[op][0] >= level:
            line = self.line
            self.next()
            right = self.infix(self.infixes[op][0] + 1 - self.infixes[op][1])
            left = Node("app", line, f=Node("name", line, name=op), x=Node("tuple", line, parts=[left, right]))
        return left

    def begins(self):
        kind, value, *_ = self.toks[self.i]
        return kind in ("number", "string", "char") or kind in ("name", "sign") and value not in self.infixes or kind == "word" and value in ("(", "[", "{", "#", "let", "op")

    def application(self):
        left = self.atomic()
        while self.begins():
            left = self.array_call(left, self.atomic())
        return left

    @staticmethod
    def array_call(f, x):
        """f x; for a function of the structure Array the same with a reference to a vector"""
        line, name = f.line, f.name if f.k == "name" else ""

        def call(f, *args):
            return Node("app", line, f=Node("name", line, name=f), x=args[0] if len(args) == 1 else Node("tuple", line, parts=list(args)))
        if name not in ("Array.array", "Array.sub", "Array.update") or x.k != "tuple":
            return Node("app", line, f=f, x=x)
        if name == "Array.array":
            return call("ref", call("Vector.filled", *x.parts))
        array, *rest = x.parts
        if name == "Array.sub":
            return call("Vector.sub", call("!", array), *rest)
        return call(":=", array, call("Vector.changed", *rest, call("!", array)))

    def atomic(self):
        line, (kind, value, *_) = self.line, self.toks[self.i]
        if kind in ("number", "string", "char"):
            self.i += 1
            return Node("lit", line, kind=kind, value=value)
        if self.take("("):
            if self.take(")"):
                return Node("tuple", line, parts=[])
            parts = [self.expression()]
            if self.at(";"):
                while self.take(";"):
                    parts.append(self.expression())
                self.expect(")")
                return self.sequence(parts)
            while self.take(","):
                parts.append(self.expression())
            self.expect(")")
            return parts[0] if len(parts) == 1 else Node("tuple", line, parts=parts)
        if self.take("["):
            result = Node("name", line, name="nil")
            for e in reversed(self.many(self.expression, "]")):
                result = Node("app", line, f=Node("name", line, name="::"), x=Node("tuple", line, parts=[e, result]))
            return result
        if self.take("{"):
            fields = {}
            while not self.take("}"):
                label = self.next()
                self.expect("=")
                fields[label] = self.expression()
                self.take(",")
            return Node("record", line, fields=fields)
        if self.take("#"):
            return Node("select", line, label=self.next())
        if self.take("let"):
            decls = self.declarations("in")
            self.expect("in")
            parts = [self.expression()]
            while self.take(";"):
                parts.append(self.expression())
            self.expect("end")
            return Node("let", line, decls=decls, e=self.sequence(parts))
        self.take("op")
        if self.at("="):
            self.next()
            return Node("name", line, name="=")
        if not self.is_name():
            self.fail("an expression")
        return Node("name", line, name=self.next())

    @staticmethod
    def sequence(parts):
        result = parts[-1]
        for e in reversed(parts[:-1]):
            result = Node("let", e.line, decls=[Node("val", e.line, p=Node("wild", e.line), e=e, comment="")], e=result)
        return result

    # ---- declarations ----
    def declarations(self, *ends):
        found = []
        while not self.at(*ends) and self.toks[self.i][0] != "end":
            if not self.take(";"):
                found += self.declaration()
        return found

    def declaration(self):
        (_, _, line, comments), word = self.toks[self.i], self.next()
        comment = "\n".join(re.sub(r"\n[ \t]*", "\n", c[2:-2].strip(" \t\n*")) for c in comments[-1:])
        if word == "val":
            found = []
            while True:
                if self.at("rec"):
                    self.fail("a function by `fun`, not `val rec`,")
                p = self.pattern()
                self.expect("=")
                found.append(Node("val", line, p=p, e=self.expression(), comment=comment if not found else ""))
                if not self.take("and"):
                    return found
        if word == "fun":
            functions = [self.function()]
            while self.take("and"):
                functions.append(self.function())
            return [Node("fun", line, functions=functions, comment=comment)]
        if word in ("datatype", "type"):
            found = []
            while True:
                found.append(self.type_binding(word))
                if not self.take("and"):
                    break
            abbreviations = []
            if self.take("withtype"):
                while True:
                    abbreviations.append(self.type_binding("type"))
                    if not self.take("and"):
                        break
            return [Node(word, line, types=found, abbreviations=abbreviations, comment=comment)]
        if word == "exception":
            name = self.name()
            if self.take("="):
                return [Node("same_exception", line, name=name, other=self.name())]
            return [Node("exception", line, name=name, t=self.type() if self.take("of") else None, comment=comment)]
        if word == "open":
            names = []
            while self.toks[self.i][0] == "name":
                names.append(self.next())
            return [Node("open", line, names=names)]
        if word == "local":
            hidden = self.declarations("in")
            self.expect("in")
            shown = self.declarations("end")
            self.expect("end")
            return [Node("local", line, hidden=hidden, shown=shown)]
        if word == "structure":
            name = self.name()
            if not self.take("="):
                self.next()    # : or :> with a signature
                while not self.take("="):
                    self.next()
            if self.take("struct"):
                decls = self.declarations("end")
                self.expect("end")
                return [Node("structure", line, name=name, decls=decls, comment=comment)]
            alias = self.name()
            if self.take("("):    # what a functor gives
                depth = 1
                while depth:
                    depth += self.at("(") - self.at(")")
                    self.next()
                return [Node("functor", line, name=name)]
            return [Node("structure", line, name=name, alias=alias, decls=None, comment=comment)]
        if word == "functor":
            name = self.name()
            while not self.take("struct"):
                self.next()
            self.skip_to_end()
            return [Node("functor", line, name=name)]
        if word in ("infix", "infixr"):
            level = int(self.next()) if self.toks[self.i][0] == "number" else 0
            while self.toks[self.i][0] in ("name", "sign"):
                self.infixes[self.next()] = (level, int(word == "infixr"))
            return []
        if word == "signature":
            depth = 0
            while True:
                here = self.next()
                depth += (here in ("sig", "struct")) - (here == "end")
                if here == "end" and not depth:
                    return []
        if word == "use" and self.toks[self.i][0] == "string":    # the files are given in their order
            self.next()
            return []
        if self.toks[self.i - 1][0] == "name":    # an expression, for what it does
            self.i -= 1
            return [Node("val", line, p=Node("wild", line), e=self.expression(), comment="")]
        raise Refused(f"line {line}: a declaration with `{word}` is not translated")

    def skip_to_end(self):
        """After `struct`, `sig` or the like: to the `end` that belongs to it"""
        depth = 1
        while depth:
            here = self.toks[self.i][0] == "word" and self.toks[self.i][1]
            self.next()
            depth += (here in ("sig", "struct", "let", "local", "abstype")) - (here == "end")

    def type_binding(self, word):
        line, params = self.line, []
        if self.toks[self.i][0] == "tyvar":
            params = [self.next()]
        elif self.take("("):
            params = self.many(self.next, ")")
        name = self.name()
        self.expect("=")
        if word == "type":
            return Node("abbreviation", line, name=name, params=params, t=self.type())
        self.take("|")
        constructors = []
        while True:
            constructors.append((self.name(), self.type() if self.take("of") else None))
            if not self.take("|"):
                return Node("data", line, name=name, params=params, constructors=constructors)

    def function(self):
        line, clauses, name = self.line, [], None
        while True:
            patterns = []
            if self.toks[self.i][0] == "name" and self.toks[self.i + 1][0] in ("name", "sign") and self.toks[self.i + 1][1] in self.infixes:
                left, found = self.atomic_pattern(), self.next()    # fun a IN b = ...
                patterns.append(Node("tuple", line, parts=[left, self.atomic_pattern()]))
            else:
                self.take("op")
                found = self.name()
            if name not in (None, found):
                self.fail(name)
            name = found
            while self.atomic_pattern_begins():
                patterns.append(self.atomic_pattern())
            result = self.type() if self.take(":") else None
            self.expect("=")
            e = self.expression()
            clauses.append((patterns, Node("typed", e.line, e=e, t=result) if result else e))
            if not self.take("|"):
                return Node("function", line, name=name, clauses=clauses)


def program(text):
    parser = Parser(text)
    found = parser.declarations()
    if parser.toks[parser.i][0] != "end":
        parser.fail("a declaration")
    return found
