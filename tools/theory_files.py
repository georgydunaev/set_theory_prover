#!/usr/bin/env python3
"""Theory files (.obt) that use others: which files a file uses, and the verdicts that are remembered.

`use "FILE.obt";` stands alone on a line before the first block; the path starts at the directory of
the file. program/obt/obt_files.ML checks a file after the statements of the files it uses.

[WHY] A verdict is kept under a hash of the type checker, of the program that runs it, of the version of Poly/ML and
of every text that the check read, so it is the verdict of exactly this check. Of a used file the check reads
only what `without_proofs` leaves, and of the statements there only those that it names (`Files.given`), so a new proof, a comment or a
statement that nothing names forgets no verdict but that of the file itself. `fresh` ignores what is kept and leaves out no statement. The type
checker and the texts are read once and passed on as read: a file that changes meanwhile does not get the verdict of
its old text. The hash is no signature (decision systems/signed-verdicts): it finds changes, not forgeries.
"""
import contextlib
import functools
import hashlib
import json
import os
import re
import secrets
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from tools import admissible, step_memory, theory_notation  # noqa: E402
from tools.polyml import poly_version  # noqa: E402

STORE = os.path.join(REPO, "build", "obt_verdicts")
# [WHY] In the cloud each thread has a new clone, and the first check of a file with 363 used files took more than five minutes. So the
# verdicts are also kept in the folder that the threads share. The names there say all that decides a verdict, as in STORE.
SHARED_STORE = os.path.join(step_memory.memory(), "obt_verdicts")
WRITTEN = os.path.join(REPO, "build", "obt_written")
WRITTEN_KEPT = 5000    # files, 50 kB each; texts/ has about 1,000
CHECKER = [os.path.join(REPO, "program", "obt", name) for name in ("obt_type_checker.ML", "obt_fill.ML", "obt_files.ML")]
DRIVER = os.path.join(REPO, "tools", "theory_check.py")
CONST = re.compile(r"(?<!\S)Const(?!\S)(.*?)(?<!\S)End(?!\S)", re.S)
USE = re.compile(r'\s*(?:use|model)\s+"([^"\n]+\.obt)"\s*;\s*(#.*)?$')
MODEL = re.compile(r'^\s*model\s+"([^"\n]+\.obt)"\s*;', re.M)    # a file with admissible constants uses it, those who use that file do not


def content(path):
    with open(path, "rb") as f:
        return f.read()


class UseError(Exception):
    """A `use` line that cannot be followed."""


def split(text, shown):
    """(the paths of the `use` lines, the text without these lines; the line numbers stay)."""
    paths, lines, head = [], text.split("\n"), True
    for i, line in enumerate(lines):
        code = line.split("#", 1)[0].strip()
        if not code:
            continue
        found = USE.match(line)
        if found and head:
            paths.append(found.group(1))
            lines[i] = ""
        elif re.match(r'(?:use|model)\s*"', code):
            raise UseError(f'{shown}, line {i + 1}: expected use "FILE.obt"; alone on a line, before the first block')
        else:
            head = False
    return paths, "\n".join(lines)


def assumed_constants(text):
    """The constants of a text that no computation rule of their Const block mentions on its left side.
    [WHY] Such a constant is an assumption as an axiom is: Const c c : False ; End ; proves False. The type checker calls it a
    rule, like the rules of a type, so its verdict alone does not tell. A left side only has to mention the constant, as the type
    checker asks: (In x c) =COMP= ... says what c is."""
    found = []
    text = re.sub(r'"(?:[^"\\\n]|\\.)*"|#[^\n]*', " ", text)
    for block in CONST.findall(re.sub(r"([();])", r" \1 ", text)):
        typings, *rules = re.split(r"\sComputation\s", block + " ", maxsplit=1)
        names = [statement.split()[1 if i else 0] for i, statement in enumerate(typings.split(";")) if statement.strip()]
        left = {word for rule in "".join(rules).split(";") for word in rule.split("=COMP=")[0].rpartition("|-")[2].split()}
        found += [name for name in names if name not in left]
    return found


PIECE = re.compile(r'"(?:[^"\\\n]|\\.)*"|#[^\n]*|[ \t\n\v\f\r]+|:=|;|[^"#\s:;]+|.', re.S)
SECTIONS = ("Formation", "Introduction", "Elimination", "Computation", "Uniqueness")
PROVED = ("Thm", "Schema", "abbrevPrf")


def without_proofs(text):
    """What a file that uses `text` sees of it: no comments, and `0` in the place of each proof. Everything else stays: statements,
    rules, definitions with their bodies, labels, the names and the order of the blocks.
    [WHY] ObtFiles.useFile puts away the proofs that it reads (`withoutProof`), so any term may stand there. A `;` stands only at
    the end of a statement, and `:=` only before a proof or the body of a definition, never inside a term. The type checker
    gets this text, not the whole one: so a mistake here cannot leave a verdict standing that a new check would not give."""
    kept, word, proof, gap = [], None, False, False    # word: the first one of the block
    for piece in PIECE.findall(text):
        if piece[0] in "# \t\n\v\f\r":
            gap = True
            continue
        if piece == ";":
            word, proof = None, False
        elif proof:
            continue
        elif word is None:
            word = piece
        kept.append(" " + piece if gap else piece)
        gap = False
        if piece == ":=" and word in PROVED:
            kept.append(" 0")
            proof = gap = True
    return "".join(kept)


def signatures(text):
    """The declarations of a theory file for a reader: comments before a block, parameters and types of the constants, forms of
    the types, statements; no computation or elimination rules, bodies of definitions or proofs.
    [WHY] To use a program of another file one needs the types of its functions, about a quarter of the text; one line for each, so grep finds one."""
    shown, comments, block, word, keep = [], [], [], None, True
    # word: the first one of the block; keep: this part of the block is shown
    for piece in PIECE.findall(text):
        if word is None:
            if piece[0] == "#":
                comments.append(piece.rstrip("\n"))
            elif piece.isspace():
                if piece.count("\n") > 1:
                    comments = []
            elif piece != ";":    # the one after End
                word, block, keep = piece, [piece], True
            continue
        if piece[0] == "#":
            continue
        if word in ("Const", "Type") and piece in SECTIONS:
            keep = piece in ("Formation", "Introduction")
        ended = piece == "End" if word in ("Const", "Type") else piece == ";"
        if piece == ":=":
            keep = False
        if ended:
            shown += comments + [" ".join("".join(block).split()) + ("" if word in ("Const", "Type") else " ;")]
            comments, word = [], None
        elif keep:
            block.append(piece)
    return "\n".join(shown) + "\n"


# [WHY] The name of a theorem holds only these characters; one with subscripts in braces, as x_{1}, is a variable (obt_type_checker.ML).
WORD = re.compile(r"[A-Za-z0-9_']+")
SENTENCE = re.compile(r'(?:"(?:[^"\\\n]|\\.)*"|[^;"]|")*;?')
STATEMENT = re.compile(rf"\s*(?:{'|'.join(PROVED)})\s+([A-Za-z0-9_']+)[\s:(].*:=\s*0\s*;\Z", re.S)


def sentences(text):
    """The text that `without_proofs` gives, cut after each `;`: (the name of the theorem that is stated there, or None; the piece)."""
    return [(found and found[1], piece) for piece in SENTENCE.findall(text) if piece for found in [STATEMENT.match(piece)]]


def words(text):
    return set(WORD.findall(text))


def plain(value, numbers):
    """The Notation blocks of a file as lists that are equal whenever the blocks mean the same.
    [WHY] theory_notation.py numbers the binders anew in each run and collects names in sets, so neither the numbers nor the order in
    which a table of binders was filled says anything. The order of the signs does, and stays."""
    if isinstance(value, dict):
        rows = value.items()
        if all(v is None or isinstance(v, int) for v in value.values()):
            rows = [(k, v if v is None else numbers.setdefault(v, len(numbers))) for k, v in sorted(rows)]
        return [[k, plain(v, numbers)] for k, v in rows]
    return [plain(v, numbers) for v in value] if isinstance(value, (list, tuple)) else value


class Files:
    """Theory files, each read once.
    stored: whether the texts that an earlier process has written out may be used, and the saved states of the type checker."""

    def __init__(self, stored=True):
        self.stored = stored
        self.texts = {}       # path -> what the type checker reads: without `use` lines, local notation written out
        self.seen = {}        # path -> what the type checker reads of it when another file uses it
        self.admitted = {}    # path -> its admissible constants and axioms (tools/admissible.py)
        self.notations = {}   # path -> its Notation blocks
        self.signs = {}       # path -> a hash of its signs and symbols
        self.symbols = {}     # path -> the names that its blocks declare
        self.direct = {}
        self.sights = {}      # path -> the files that it sees
        self.open = {}        # path -> those of them that its users see too, and itself: not the files that only make a model
        self.closures = {}    # path -> its closure. [WHY] Without it each way through the `use` lines is walked: minutes for texts/.
        self.keys = {}
        self.digests = {}     # text -> its hash
        self.pieces = {}      # path -> its sentences, and the words of those that state no theorem
        self.stated = {}      # path -> the names of the theorems that it states -> the words of the statement
        self.chosen = {}      # (path, the names that are kept) -> its text with these statements only
        self.shown = {}       # path -> the texts of the files it uses, as the type checker gets them
        self.left_out = {}    # path -> the names of the theorems that these texts do not state
        self.whole_ones = set()    # files that get all statements
        self.checked = {}     # path -> its verdicts, or None if the check did not end: the checks made with this object
        self.seconds = {}     # path -> the time of that check
        self.alone = set()    # files whose check did not end in a process with others

    @functools.cached_property
    def checker(self):
        return [content(source) for source in CHECKER]

    @functools.cached_property
    def system(self):
        """What decides a verdict besides the texts. [WHY] No commit: it changes with every other file, and does not show an edit."""
        return [*self.checker, content(DRIVER), poly_version().encode()]

    def read(self, path):
        with open(path, encoding="utf-8") as f:
            return f.read()

    def closure(self, path, above=()):
        """The files on which the verdict on `path` rests, each after those it uses; then `path`. Not all of them are seen by it (`sight`)."""
        path = os.path.realpath(path)
        if path in above:
            raise UseError("files use each other: " + " -> ".join(os.path.basename(p) for p in above + (path,)))
        if path in self.closures:
            return list(self.closures[path])
        text = None
        if path not in self.texts:
            try:
                text = self.read(path)
                models = set(MODEL.findall(text))
                names, text = split(text, path)
            except OSError as e:
                raise UseError(f"{path}: {e.strerror}" + (f" (used by {above[-1]})" if above else "")) from e
            self.direct[path] = [os.path.join(os.path.dirname(path), name) for name in names]
        order = []
        for used in self.direct[path]:
            order += [p for p in self.closure(used, above + (path,)) if p not in order]
        if text is not None:
            try:
                text, self.admitted[path] = admissible.proved(text)
            except admissible.AdmissibleError as e:
                raise UseError(f"{path}, {e}") from e
            shown = {p for used in self.direct[path] for p in self.open[os.path.realpath(used)]}
            self.sights[path] = sight = [p for p in order if p in shown]
            known = {name: value for p in sight for name, value in self.notations[p].items()}
            self.symbols[path] = theory_notation.declared_symbols(text)
            key = self.written_key(path, text, sight) if self.stored else None
            self.texts[path], self.notations[path] = read_written(key), {}
            if self.texts[path] is None:
                try:
                    self.texts[path], self.notations[path] = theory_notation.written_out(
                        text, known, path, frozenset().union(*(self.symbols[p] for p in sight)))
                except theory_notation.NotationError as e:
                    del self.texts[path]
                    raise UseError(str(e)) from e
                if not self.notations[path]:    # [WHY] The few files with a Notation are written out each time.
                    write_written(key, self.texts[path])
            self.open[path] = {path}.union(*(self.open[os.path.realpath(used)] for name, used in zip(names, self.direct[path]) if name not in models))
            self.keep_apart(path, models)
        self.closures[path] = order + [path]
        return order + [path]

    def sight(self, path):
        """The files whose declarations `path` may name, each after those it uses, without `path`: those behind a line `model` of another file are not among them."""
        path = os.path.realpath(path)
        self.closure(path)
        return self.sights[path]

    def keep_apart(self, path, models):
        """What the users of `path` see names nothing that only its models declare. [WHY] Another file may declare such a name again, with another
        meaning, and then a law of `path` would be a wrong axiom about it."""
        if not models:
            return
        if not self.admitted[path]:
            raise UseError(f"{path}: `model` is for a file with admissible constants or axioms; write `use`")
        given = frozenset().union(*(self.symbols[p] for p in self.open[path]))
        hidden = frozenset().union(*(self.symbols[p] for p in self.sights[path] if p not in self.open[path])) - given
        named = sorted(words(self.seen_by_users(path)) & hidden)
        if named:
            raise UseError(f"{path}: its users do not see {', '.join(named)}, which only a model declares: name its file with `use`, or write another law")

    @functools.cached_property
    def writer(self):
        """What decides the written-out text besides the texts."""
        return "".join([hashlib.sha256(content(module.__file__)).hexdigest() for module in (theory_notation, theory_notation.theory_algebra)] + [sys.version])

    def written_key(self, path, text, order):
        """A hash of all that `written_out` gets: the text, and the signs and symbols of the used files.
        [WHY] It gets nothing else of them, so a new proof there changes nothing."""
        def digest(value):
            return hashlib.sha256(value.encode()).hexdigest()
        for p in order:
            if p not in self.signs:
                self.signs[p] = digest(json.dumps([sorted(self.symbols[p]), self.plain_notations(p)]))
        return digest("\n".join([self.writer, digest(text), *(self.signs[p] for p in order)]))

    def plain_notations(self, path):
        return plain(self.notations[path], {})

    def whole(self, path):
        """One text without `use` lines: the files that `path` uses, then `path`."""
        return "\n".join(self.parts(path))

    def parts(self, path):
        """The files that `path` uses, then `path`, for a program that reads them as one text. Of a used file with admissible constants it is what the
        users see. [WHY] Their proofs were checked with the constants and not with the model, which can take more steps than there are."""
        used = self.sight(path)
        return [*(admissible.for_users(self.texts[p], self.admitted[p]) for p in used), self.texts[os.path.realpath(path)]]

    def seen_by_users(self, path):
        if path not in self.seen:
            self.seen[path] = admissible.for_users(without_proofs(self.texts[path]), self.admitted[path])
        return self.seen[path]

    def cut(self, path):
        if path not in self.pieces:
            pieces = sentences(self.seen_by_users(path))
            self.pieces[path] = pieces, words(" ".join(piece for name, piece in pieces if not name))
            self.stated[path] = {name: words(piece) for name, piece in pieces if name}
        return self.pieces[path]

    def given(self, path):
        """What the type checker gets of the files that `path` uses: of each, in their order, all rules, axioms and definitions, and the
        statements of those theorems whose names stand in `path`, in one of these rules or definitions, or in a statement that is given.
        [WHY] A file with 363 used files names 81 of their 6,993 statements, and without the others its check takes 2 s, not 20 s. A statement that
        is missing by a mistake here can only make a proof be refused: then the check is repeated with all of them (theory_check.py).
        A name that is declared twice is found by the type checker when it stands in `path`, since it is given then; when two used files
        declare a name, all statements are given, so that the type checker finds it."""
        path = os.path.realpath(path)
        if path not in self.shown:
            used = self.sight(path)
            self.left_out[path] = set()
            texts = None if not self.stored or path in self.whole_ones else self.selected(path, used)
            seen = dict(zip(used, [self.seen_by_users(p) for p in used] if texts is None else texts))
            # [WHY] One text for each file of the closure: a file that only makes a model of another one gives nothing.
            self.shown[path] = [seen.get(p, "") for p in self.closure(path)[:-1]]
        return self.shown[path]

    def selected(self, path, used):
        cuts = [self.cut(p) for p in used]
        stated = {}
        for p in used:
            stated.update(self.stated[p])
        if len(frozenset().union(*(self.symbols[p] for p in used))) != sum(len(self.symbols[p]) for p in used) \
                or len(stated) != sum(len(self.stated[p]) for p in used):
            return None
        todo = [words(self.texts[path]), *(others for _, others in cuts)]
        kept = set()
        while todo:
            new = (todo.pop() & stated.keys()) - kept
            kept |= new
            todo += [stated[name] for name in new]
        self.left_out[path] = stated.keys() - kept
        texts = []
        for p, (pieces, _) in zip(used, cuts):
            names = frozenset(self.stated[p].keys() & kept)
            if (p, names) not in self.chosen:
                self.chosen[p, names] = "".join(piece for name, piece in pieces if not name or name in names)
            texts.append(self.chosen[p, names])
        return texts

    def give_all(self, path):
        """From now on `path` gets all statements of the files that it uses."""
        self.whole_ones.add(path)
        for kept in (self.shown, self.keys):
            kept.pop(path, None)

    def digest(self, text):
        if text not in self.digests:
            self.digests[text] = hashlib.sha256(text.encode()).hexdigest()
        return self.digests[text]

    def key(self, path):
        path = os.path.realpath(path)
        if path not in self.keys:
            self.closure(path)
            digest = hashlib.sha256()
            for part in self.system + [text.encode() for text in [*map(self.digest, self.given(path)), self.texts[path]]]:
                digest.update(len(part).to_bytes(8, "big") + part)
            self.keys[path] = digest.hexdigest()
        return self.keys[path]

    def verdicts(self, path, fresh=False):
        """The verdicts on `path` that need no new check, or None; `fresh`: only those of this object."""
        return self.checked[path] if path in self.checked else None if fresh else remembered(self.key(path))

    def rules_of_used(self, path):
        """For each file that `path` uses: the number of its rules, the names of its axioms and of its assumed constants.
        The files were checked before."""
        found = []
        for used in self.closure(path)[:-1]:
            blocks = remembered(self.key(used))
            axioms, constants = self.assumed(used, blocks)
            found.append({"file": used, "rules": sum(b["kind"] == "rule" for b in blocks), "axioms": axioms, "constants": constants})
        return found

    def assumed(self, path, blocks):
        """The axioms and the constants that a file assumes, by the verdicts on its blocks: not those that it proves admissible (tools/admissible.py)."""
        path = os.path.realpath(path)
        refused = {b["block"] for b in blocks if b["problem"]} | self.admitted[path].keys()
        axioms = [b["block"] for b in blocks if b["kind"] == "rule" and b["part"] == "Axiom"]
        return tuple([name for name in names if name not in refused] for names in (axioms, assumed_constants(self.texts[path])))


def read_written(key):
    """The written-out text that is stored under this key, or None. It begins with its own hash."""
    try:
        data = content(os.path.join(WRITTEN, key)) if key else b""
    except OSError:
        return None
    checksum, _, text = data.partition(b"\n")
    return text.decode() if checksum == hashlib.sha256(text).hexdigest().encode() else None


def write_written(key, text):
    if not key:
        return
    os.makedirs(WRITTEN, exist_ok=True)
    data, part = text.encode(), os.path.join(WRITTEN, f"{key}.{os.getpid()}")
    with open(part, "wb") as f:
        f.write(hashlib.sha256(data).hexdigest().encode() + b"\n" + data)
    os.replace(part, os.path.join(WRITTEN, key))
    names = os.listdir(WRITTEN) if key.startswith("00") else []    # now and then
    if len(names) > WRITTEN_KEPT:
        paths = sorted((os.path.join(WRITTEN, name) for name in names), key=lambda p: os.path.getmtime(p) if os.path.exists(p) else 0)
        for old in paths[:len(names) - WRITTEN_KEPT // 2]:
            with contextlib.suppress(OSError):
                os.unlink(old)


def remembered(key):
    for store in (STORE, SHARED_STORE):
        try:
            with open(os.path.join(store, key + ".json"), encoding="utf-8") as f:
                blocks = json.load(f)
        except (OSError, ValueError):
            continue
        if store != STORE:
            remember(key, blocks, (STORE,))    # the shared folder is slower
        return blocks
    return None


def remember(key, blocks, stores=None):
    for store in stores or (STORE, SHARED_STORE):
        os.makedirs(store, exist_ok=True)
        target = os.path.join(store, key + ".json")
        part = f"{target}.{secrets.token_hex(8)}"    # [WHY] No process number: two machines may have the same one.
        with open(part, "w", encoding="utf-8") as f:
            json.dump(blocks, f)
        os.replace(part, target)


if __name__ == "__main__":
    # theory_files.py FILE.obt OUT: the file with the files it uses, as one text (html_common.ML, theory_file_text)
    if len(sys.argv) != 3:
        sys.exit("usage: theory_files.py FILE.obt OUT")
    try:
        joined = Files().whole(sys.argv[1])
    except UseError as error:
        sys.exit(str(error))
    with open(sys.argv[2], "w", encoding="utf-8") as output:
        output.write(joined)
