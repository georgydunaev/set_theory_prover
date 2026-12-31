#!/usr/bin/env python3
"""Runs the grammars of the source formats, docs/reference/syntaxes/grammars/*.peg, on files.

    python3 tools/peg.py GRAMMAR.peg FILE...

The meaning of a grammar is defined in docs/reference/syntaxes/file_syntax_common.tex; this program is
that definition as code. The PDFs print the same .peg files (tests/test_file_syntaxes.py).
"""
import re
import sys
import threading

META = re.compile(r"\s*(?:(<-)|('[^']*')|([A-Za-z_]+)|([/*+?&!(),]))")


class Refused(Exception):
    """A text that the grammar does not derive."""


class Grammar:
    def __init__(self, path):
        with open(path, encoding="utf-8") as f:
            lexemes, syntax = f.read().split("%syntax\n")
        self.lexemes, self.equal = [], {}
        for line in lexemes.split("\n")[1:]:
            if line.strip():
                kind, pattern = line.split(None, 1)
                if kind == "equal":
                    # split first: the bytes \x85 and \xa0 count as blanks in Python
                    self.equal.update([re.sub(r"\\x([0-9a-f]{2})", lambda m: chr(int(m[1], 16)), word) for word in pair.split()]
                                      for pair in pattern.split(", "))
                else:
                    self.lexemes.append((kind, re.compile(pattern)))
        self.classes = {kind for kind, _ in self.lexemes}
        self.rules = {}
        for definition in re.split(r"\n(?=\S)", syntax.strip()):
            name, body = definition.split("<-", 1)
            self.items = [m.groups() for m in META.finditer(body.strip() + " ")]
            if META.sub("", body).strip():
                raise ValueError(f"{path}: cannot read the rule {name.strip()}: {META.sub('', body).strip()}")
            self.at = 0
            if name.strip() in self.rules:
                raise ValueError(f"{path}: two rules for {name.strip()}")
            self.rules[name.strip()] = self.choice()
            if self.at != len(self.items):
                raise ValueError(f"{path}: cannot read the rule {name.strip()}")
        for name in self.used(list(self.rules.values())):
            if name not in self.rules and name not in self.classes | {"end", "any"}:
                raise ValueError(f"{path}: no rule for {name}")
        self.literals = self.quoted(list(self.rules.values()))

    def used(self, node):
        if isinstance(node, tuple) and node[0] == "name":
            return {node[1]}
        return set().union(*[self.used(n) for n in node if isinstance(n, (tuple, list))], set())

    def quoted(self, node):
        if isinstance(node, tuple) and node[0] == "lit":
            return {node[1]}
        return set().union(*[self.quoted(n) for n in node if isinstance(n, (tuple, list))], set())

    # the grammar of grammars
    def mark(self):
        return self.items[self.at][3] if self.at < len(self.items) else None

    def choice(self):
        options = [self.sequence()]
        while self.mark() == "/":
            self.at += 1
            options.append(self.sequence())
        return options[0] if len(options) == 1 else ("or", options)

    def sequence(self):
        parts = []
        while self.at < len(self.items) and self.mark() not in ("/", ")", ","):
            parts.append(self.prefix())
        return parts[0] if len(parts) == 1 else ("seq", parts)

    def prefix(self):
        if self.mark() in ("&", "!"):
            kind = self.mark()
            self.at += 1
            return (kind, self.suffix())
        return self.suffix()

    def suffix(self):
        _, literal, name, mark = self.items[self.at]
        self.at += 1
        if literal:
            node = ("lit", literal[1:-1])
        elif name == "split" and self.mark() == "(":
            parts = []
            while self.mark() != ")":
                self.at += 1
                parts.append(self.choice())
            self.at += 1
            node = ("split", *parts)
        elif name:
            node = ("name", name)
        else:
            assert mark == "(", mark
            node = self.choice()
            assert self.mark() == ")"
            self.at += 1
        while self.mark() in ("*", "+", "?"):
            node = (self.mark(), node)
            self.at += 1
        return node

    # texts
    def tokens(self, text):
        """(class, text, line): at each place the longest lexeme, of the first class that has one so long."""
        found, at, line = [], 0, 1
        while at < len(text):
            best = max(((m.end(), kind) for kind, pattern in self.lexemes if (m := pattern.match(text, at))),
                       key=lambda pair: pair[0], default=(at, None))
            if best[0] == at:
                raise Refused(f"line {line}: no lexeme begins with {text[at:at + 10]!r}")
            if best[1] != "skip":
                lexeme = text[at:best[0]]
                if lexeme in self.equal:  # it counts as the other lexeme, with that one's class
                    lexeme = self.equal[lexeme]
                    kind = next(k for k, pattern in self.lexemes if pattern.fullmatch(lexeme))
                else:
                    kind = best[1]
                found.append((kind, lexeme, line))
            line += text.count("\n", at, best[0])
            at = best[0]
        return found

    def check(self, text, start="file"):
        """Raises Refused unless the text is derived from the nonterminal `start`."""
        self.toks = self.tokens(text)
        self.furthest, self.memo = 0, {}
        if self.match(self.rules[start], 0, len(self.toks), True) != len(self.toks):
            at = self.furthest
            place = f"line {self.toks[at][2]}: at " + " ".join(t for _, t, _ in self.toks[at:at + 8]) \
                if at < len(self.toks) else "at the end"
            raise Refused(place)

    def match(self, node, at, end, top=False):
        """The place after the longest prefix of tokens[at:end] that the expression takes, or None."""
        kind = node[0]
        if kind == "lit":
            if at < end and self.toks[at][1] == node[1] and self.toks[at][0] != "STRING":
                self.furthest = max(self.furthest, at + 1)
                return at + 1
            return None
        if kind == "name":
            name = node[1]
            if name == "end":
                return at if at == end else None
            if name == "any":
                return at + 1 if at < end else None
            if name in self.classes:
                if at < end and self.toks[at][0] == name:
                    self.furthest = max(self.furthest, at + 1)
                    return at + 1
                return None
            key = (name, at, end)
            if key not in self.memo:
                self.memo[key] = self.match(self.rules[name], at, end)
            return self.memo[key]
        if kind == "seq":
            for part in node[1]:
                at = self.match(part, at, end, top)
                if at is None:
                    return None
            return at
        if kind == "or":
            for option in node[1]:
                after = self.match(option, at, end)
                if after is not None:
                    return after
            return None
        if kind in "*+?":
            count = 0
            while True:
                after = self.match(node[1], at, end)
                if after is None or after == at:
                    break
                at, count = after, count + 1
                if top:
                    self.memo.clear()  # a declaration is never read again
                if kind == "?":
                    break
            return at if count or kind != "+" else None
        if kind == "&":
            return None if self.match(node[1], at, end) is None else at
        if kind == "!":
            return at if self.match(node[1], at, end) is None else None
        assert kind == "split"
        _, left, sign, right, follow = node
        depth = 0
        for k in range(at, end):
            text = self.toks[k][1]
            if depth == 0:
                after = self.match(sign, k, end)
                if after is not None and self.match(left, at, k) == k:
                    last = self.match(right, after, end)
                    if last is not None and self.match(follow, last, end) is not None:
                        return last
            if text in ("(", "[", "{", "<|", "<<", "[|", "let"):
                depth += 1
            elif text in (")", "]", "}", "|>", ">>", "|]", "end"):
                depth -= 1
            if depth < 0 or text == ";":
                return None
        return None


def main(grammar, files):
    grammar, wrong = Grammar(grammar), 0
    for path in files:
        with open(path, encoding="latin-1") as f:
            text = f.read()
        try:
            grammar.check(text)
            print(f"{path}: derived")
        except Refused as problem:
            print(f"{path}: not derived: {problem}")
            wrong = 1
    return wrong


def deep(function, *arguments):
    """The value of the function, run with a stack for deeply nested terms."""
    result = []
    sys.setrecursionlimit(1000000)
    threading.stack_size(1000 * 1024 * 1024)
    thread = threading.Thread(target=lambda: result.append(function(*arguments)))
    thread.start()
    thread.join()
    if not result:
        raise RuntimeError("no result")
    return result[0]


if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    sys.exit(deep(main, sys.argv[1], sys.argv[2:]))
