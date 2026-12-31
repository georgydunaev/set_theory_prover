"""Where each word and sign of a theory file (.obt) leads: a variable to the place that binds it, a local name or sign to its `let`
or `where`, a word or sign of the language to its page (docs/reference/proof_words.txt). tools/view_obt.py writes the links.

[WHY] This reads the tokens of view_obt.read_tokens and no terms, as the viewer does: it checks nothing, and a wrong link would prove
nothing. One rule gives nearly all scopes: a name holds from the place that binds it to the end of the parentheses, or of the
`proof ... qed`, around this place. test_every_word_leads_somewhere (tests/test_obt.py) reads all texts and finds what has no place.
"""
import re

SCALING = "\\Scaling"
SIGNS = {"=", "≠", "/=", "<", "<=", "+", "-", "*", "/", "|", SCALING}
SECTIONS = {"Formation", "Introduction", "Elimination", "Computation", "Uniqueness"}
STEPS = {"take", "assume", "have", "obtain", "let", "show", "qed"}
# signs of the language -> the entry of docs/reference/proof_words.txt; words have an entry of their own name
MARKS = {"(": "paren", ")": "paren", ":": "colon", ":=": "defined-as", "->": "arrow", "=>": "double-arrow", "|-": "turnstile",
         "=COMP=": "computes-to", ".": "dot", ";": "semicolon", "*": "times", "|": "bar", "_": "left-out", ",": "comma"}
# a sign that no let gives here -> the sign from which it is made
MADE_FROM = {"≠": "=", "/=": "=", "<": "<=", "prefix -": "-", "-": "prefix -"}


class Group:
    """What stands between two parentheses, or between proof and qed, or a whole block."""

    def __init__(self, opens, names=None):
        self.opens = opens              # "(", "proof" or "block"
        self.names = dict(names or {})  # what holds here
        self.later = {}                 # what holds from the next step on
        self.own = {}                   # what holds in this step only
        self.binds = False              # only a head and variables with types so far: (Exists (x : A)
        self.premise = None             # the names that (x y : A) binds around itself
        self.bars = 0                   # |x| that are open


class Places:
    """places: number of a token -> ("token", number of the token that binds it), ("line", n) or ("address", a);
    words: number of a token -> its entry; binding: the tokens that bind a name; notations: name -> {local name or sign: ("line", n)} of the Notation blocks."""

    def __init__(self, tokens, is_premise, notations=None):
        self.places, self.words, self.binding, self.notations = {}, {}, set(), {}
        self.known = notations or {}    # those of the used files, with ("address", a)
        self.code, line = [], 1         # (kind, word, role, line, number, whether it follows its neighbour without a space)
        after = None
        for number, (kind, word, role) in enumerate(tokens):
            if kind not in ("space", "comment"):
                self.code.append((kind, word, role, line, number, after not in ("space", "comment", None)))
            after = kind
            line += word.count("\n")
        self.is_premise = lambda i: is_premise(self.code, i)
        self.outside = [{}]             # what the open sections give, the innermost last
        self.notation = None
        i = 0
        while i < len(self.code):
            i = self.block(i)

    def word(self, i):
        return self.code[i][1] if 0 <= i < len(self.code) else ""

    def role(self, i):
        return self.code[i][2] if 0 <= i < len(self.code) else None

    def is_name(self, i):
        return 0 <= i < len(self.code) and self.code[i][0] == "word" and self.role(i) not in ("keyword", "theorem", "axiom")

    # ---- names ----
    def find(self, key):
        for group in reversed(self.groups):
            for names in (group.own, group.names):
                if key in names:
                    return names[key]
        return next((names[key] for names in reversed(self.outside) if key in names), None)

    def bind(self, i):
        self.binding.add(self.code[i][4])
        return "token", self.code[i][4]

    def lead(self, i, place):
        if place and place != ("token", self.code[i][4]):
            self.places[self.code[i][4]] = place

    # ---- blocks ----
    def end_of(self, start):
        """The place after the block that begins here."""
        long = self.word(start) in ("Type", "Const") and self.role(start) == "keyword"
        i = start
        while i < len(self.code):
            if self.word(i) == ";" and (not long or self.word(i - 1) == "End"):
                return i + 1
            i += 1
        return i

    def block(self, start):
        end, first = self.end_of(start), self.word(start)
        self.groups, self.header = [Group("block")], None
        opened = self.code[start][3]
        if self.role(start) == "keyword" and first == "End":
            if len(self.outside) > 1:
                names = self.outside.pop()
                if self.notation:
                    self.notations[self.notation] = self.known[self.notation] = {k: v for k, v in names.items() if k not in self.parameters}
                    self.notation = None
        elif self.role(start) == "keyword" and first == "open":
            self.outside[-1].update(self.known.get(self.word(start + 1), {}))
            self.lead(start + 1, self.known.get("Notation " + self.word(start + 1)))
        at_file = self.role(start) == "keyword" and first in ("Section", "Notation", "let")
        if at_file and first == "let":
            self.definition(start + 1, self.groups[0].own)
            declared = self.keys(start + 1, ("line", opened))
        self.after_where(start, end)
        for i in range(start, end):
            self.read(i, start)
        if at_file and first == "let":
            self.outside[-1].update(declared)
        elif at_file:
            self.outside.append({name: ("line", self.line_of(place)) for name, place in self.groups[0].names.items()})
            if first == "Notation":
                self.notation = self.word(start + 1)
                self.known["Notation " + self.notation] = self.notations["Notation " + self.notation] = ("line", opened)
                self.parameters = set(self.groups[0].names)
        return end

    def line_of(self, place):
        return next(t[3] for t in self.code if t[4] == place[1])

    def after_where(self, start, end):
        """The names behind the last `where` of a block hold in all of it."""
        depth = found = 0
        for i in range(start, end):
            depth += {"(": 1, ")": -1, "proof": self.role(i) == "keyword", "qed": -(self.role(i) == "keyword")}.get(self.word(i), 0)
            found = found or not depth and self.role(i) == "keyword" and self.word(i) == "where"
            if found and not depth and self.word(i) in ("where", "and"):
                self.groups[0].names.update(self.keys(i + 1, self.bind(i + 1)))

    def keys(self, i, place):
        """The name or the sign that the definition at i declares."""
        if self.word(i) == "(":
            sign = next((k for k in range(i, len(self.code)) if self.word(k) == SCALING), i)
            at, key = sign, SCALING
        elif self.word(i) == "-":
            at, key = i, "prefix -"
        elif self.word(i) == "|":
            self.bind(i)
            at, key = next(k for k in range(i + 1, len(self.code)) if self.word(k) == "|"), "|"
        elif self.word(i + 1) in SIGNS:
            at, key = i + 1, self.word(i + 1)
        else:
            at, key = i, self.word(i)
        self.bind(at)
        if self.is_subscript(at + 1):
            return {key + self.word(at + 1): place, key + "_": place}
        return {key: place}

    def is_subscript(self, i):
        return 0 < i < len(self.code) and self.code[i][5] and self.word(i).startswith("_") and len(self.word(i)) > 1

    def definition(self, i, own):
        """The parameters of a definition: let x + y := ..., let inv x := ..., let |x|_F := ..."""
        if self.word(i) == "(":        # (c : S) \\Scaling_E (x : B): the variables with types are bound as everywhere
            i = next((k for k in range(i, len(self.code)) if self.word(k) == SCALING), i)
        k, named = i, self.is_name(i) and self.word(i + 1) not in SIGNS
        while k < len(self.code) and self.word(k) != ":=":
            if self.word(k) == "(":
                break
            if self.is_name(k) and not (named and k == i):
                own[self.word(k).lstrip("_") if self.is_subscript(k) else self.word(k)] = self.bind(k)
            k += 1

    # ---- the tokens of a block ----
    def read(self, i, start):
        kind, word, role, _, number, _ = self.code[i]
        group = self.groups[-1]
        if number in self.binding and word in SIGNS:       # the sign that a let declares
            return
        if role in ("keyword", "theorem", "axiom", "comment"):
            self.words[number] = word
            if word in SECTIONS and self.header is None:
                self.header = dict(group.names)
            return self.keyword(i, group)
        if role == "name":
            return
        if word == "(":
            self.words[number] = MARKS[word]
            inner = Group("(")
            if self.is_premise(i):
                k = i + 1
                inner.premise = {}
                while self.is_name(k):
                    inner.premise[self.word(k)] = self.bind(k)
                    k += 1
            else:
                inner.binds = self.is_name(i + 1) and self.word(i + 2) == "(" and self.is_premise(i + 2)
            self.groups.append(inner)
        elif word == ")":
            self.words[number] = MARKS[word]
            if len(self.groups) > 1 and group.opens == "(":
                self.groups.pop()
                if group.premise:
                    outer = self.groups[-1]
                    (outer.own if outer.own.get("obtain") else outer.names).update(group.premise)
        elif word == ";" and len(self.groups) == 1:
            self.words[number] = MARKS[word]
            if self.word(start) in ("Type", "Const"):       # the parameters of the block hold in each rule
                self.groups = [Group("block", self.header or self.groups[0].names)]
        elif group.binds and word in ("*", "|", "->", "=>"):
            self.words[number], group.binds = MARKS[word], False
        elif word in SIGNS:
            self.sign(i, group)
        elif self.is_subscript(i) and (self.word(i - 1) in SIGNS or self.code[i - 1][0] == "num"):
            self.lead(i, self.find(word[1:]))
        elif kind == "word" and self.word(i + 1) == ".":
            group.names[word] = self.bind(i)
        elif kind in ("word", "num"):
            place = self.find(word + self.word(i + 1)) or self.find(word + "_") if self.is_subscript(i + 1) else self.find(word)
            if place:
                self.lead(i, place)
            elif word == "_":
                self.words[number] = MARKS[word]
            elif kind == "num":
                self.words[number] = "number"
            elif word in ("type", "use") or word == "and" and self.word(i - 1) == ";":
                self.words[number] = word
            elif self.word(start) == "discouraged" and self.word(i - 1) == ":":
                self.words[number] = "discouraged"
        elif word in MARKS:
            self.words[number] = MARKS[word]

    def sign(self, i, group):
        _, word, _, _, number, _ = self.code[i]
        before = self.code[i - 1]
        is_left = before[0] in ("word", "num") and before[2] not in ("keyword", "theorem") or before[1] == ")" or before[1] == "|" and not group.bars
        key = word
        if word == "|":
            group.bars = 0 if group.bars else 1
        elif word == "-" and not is_left:
            key = "prefix -"
        subscripts = [self.word(i + 1), "_"] if self.is_subscript(i + 1) else [""]
        if word == "|" and group.bars:      # the subscript of |x|_E stands behind the second sign
            k = next((k for k in range(i + 1, len(self.code)) if self.word(k) == "|"), i)
            subscripts = [self.word(k + 1), "_"] if self.is_subscript(k + 1) else [""]
        for name in filter(None, (key, MADE_FROM.get(key))):
            place = next(filter(None, (self.find(name + s) for s in subscripts)), None)
            if place:
                return self.lead(i, place)
        if word in MARKS:
            self.words[number] = MARKS[word]

    def keyword(self, i, group):
        word = self.word(i)
        if word == "proof":
            self.groups.append(Group("proof"))
            return
        if group.opens != "proof":
            if word in ("where", "and"):
                group.own = {}
                self.definition(i + 1, group.own)
            return
        if word in STEPS:
            group.names.update(group.later)
            group.later, group.own = {}, {}
        if word == "qed":
            self.groups.pop()
        elif word == "take":
            k = i + 1
            while self.is_name(k):
                group.names[self.word(k)] = self.bind(k)
                k += 1
        elif word in ("assume", "have"):
            group.later[self.word(i + 1)] = self.bind(i + 1)
        elif word == "let":
            group.later.update(self.keys(i + 1, self.bind(i + 1)))
            self.definition(i + 1, group.own)
        elif word == "obtain":
            group.own["obtain"] = self.bind(i)       # until `by`, what is found is known in the facts about it
            if self.is_name(i + 1):
                group.own[self.word(i + 1)] = self.bind(i + 1)
        elif word in ("where", "and") and "obtain" in group.own:
            group.own[self.word(i + 1)] = self.bind(i + 1)
        elif word == "by" and "obtain" in group.own:
            del group.own["obtain"]
            group.later.update(group.own)
            group.own = {}
