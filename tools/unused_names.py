#!/usr/bin/env python3
"""List the names that are declared and that nothing else refers to: definitions, lemmas, axioms and symbols of the rules, in every system.

  python3 tools/unused_names.py              # write docs/generated/unused.txt; seconds, only MKTD1A is taken over from the last list
  python3 tools/unused_names.py --mktd1a     # MKTD1A too, from its loaded library (Poly/ML, tools/heap_debug.sh; minutes)

What counts, and how each system is read, stands at the head of the list (HEAD below), for its readers.
[WHY] (Morty, 2026-12-30) "If something, basically anything except a theorem, was defined, but never were referred somewhere else, its name better
be written in text file unused.txt." The list deletes nothing: a definition may be there for its readers.
[WHY] Sources are read, not certificates, so that the list takes seconds. MKTD1A is the exception: programs make many of its lemmas, and their names
stand in no file, so tools/unused_names.ML asks the loaded library. Where a text leaves a doubt, the name counts as used: the list may miss a name.
"""
import argparse
import collections
import glob
import os
import re
import subprocess
import sys
import tempfile
import textwrap

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from tools import theory_files  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402

OUT = os.path.join(REPO, "docs", "generated", "unused.txt")
HEAD = """\
# Names that are declared and that nothing else refers to.
# GENERATED FILE - do not edit by hand. Written by tools/unused_names.py; MKTD1A only with --mktd1a.
#
# Listed: definitions, abbreviations, lemmas, axioms, rules, constants, and the symbols of the rules of a type.
# Not listed: theorems, which are the results (Thm; in theory files also Schema, in MKTDS also a theorem scheme), and examples.
# Left out too: `main`, where a program starts, and the files *_model.obt, which declare the names of a Type block again to check its rules.
# A name is used when it stands in another declaration of a file that can see it: in a statement, a definition or a proof.
# - Its own declaration does not count, nor a comment, a label (discouraged, checked), a test, or a program that makes the pages.
# - A rule of a type has no name in a proof, so it counts as used when its symbol is. A type and its rules are one declaration.
# - In a theory file the local notation is written out first: a law that `by algebra` or `calc` needs is used.
# - A name that only examples use is marked "(only in examples)".
# - MKTD1A: a definition is used when another proof cites it or its symbol stands in another statement; a lemma or an axiom, when a proof of
#   the library cites it. That a program could cite it, or shows an example of a rule, does not count.
# - BASE, NBGT and MKTDS are written in Standard ML: there a name is a word of the program, or a value that holds it. The definitions that the
#   programs of MKTDS make for the library Selector proofs are not looked at.
# In doubt a name counts as used. That a name stands here is no fault: a definition or an axiom may be there for its readers.
"""
WORD = re.compile(r"\\[A-Za-z]+(?:_(?:\{\w+\}|\w))?|[A-Za-z]_\{\w+\}|[A-Za-z0-9_][\w']*")
STRING = re.compile(r'"(?:[^"\\\n]|\\.)*"')
SECTIONS = {"Formation": True, "Introduction": True, "Elimination": True, "Computation": False, "Uniqueness": False}


def read(path):
    with open(os.path.join(REPO, path), encoding="utf-8") as f:
        return f.read()


def blank(pattern, text):
    """The text with spaces for what the pattern finds, so that places stay."""
    return re.sub(pattern, lambda m: re.sub(r"[^\n]", " ", m.group()), text)


def words(text):
    return set(WORD.findall(text))


# A block of a file. parts: (names that the part declares, its words); `declares`: name -> kind. A name is used by each part
# that does not declare it. [WHY] The constants of one Const block may use each other; the rules of one type are one part.
Block = collections.namedtuple("Block", "declares parts example")


# ---- theory files (.obt) ----

def conclusion(statement):
    return statement.rpartition("|-")[2]


def subject(statement):
    """The symbol at the head of a typing `premises |- (f a b) : A`, or None: a variable, or a sign such as (a , b)."""
    found = re.match(r"\s*\(?\s*([\w'\\{}]+)", conclusion(statement))
    if not found or re.search(r"\(\s*(?:[\w']+\s+)*" + re.escape(found.group(1)) + r"(?:\s+[\w']+)*\s*[:(]", statement.rpartition("|-")[0]):
        return None
    return found.group(1)


def type_block(body, name):
    """The symbols of the rules of a type, without the variables. [WHY] The name of a block need not be a symbol: Bounded in zfct.obt."""
    pieces = re.split(r"\b(" + "|".join(SECTIONS) + r")\b", body)
    parameters = set(re.findall(r"\(\s*([\w']+)\s*[:(]", pieces[0]))
    found = {}
    for section, text in zip(pieces[1::2], pieces[2::2]):
        for statement in text.split(";") if SECTIONS[section] else []:
            symbol = subject(statement) if statement.strip() else None
            if symbol and symbol not in parameters:
                found.setdefault(symbol, "Type" if symbol == name else f"Symbol of {name}")
    return found


def const_block(body):
    """The constants with their parts: a typing belongs to its constant, a computation rule to the one at the head of its left side."""
    typings, _, rules = body.partition("Computation")
    names, parts = {}, []
    for statement in filter(str.strip, typings.split(";")):
        symbol = subject(statement)
        if symbol:
            names[symbol] = "Const"
            parts.append(({symbol}, words(statement)))
    for rule in filter(str.strip, rules.split(";")):
        inside = [w for w in WORD.findall(conclusion(rule).split("=COMP=")[0]) if w in names]
        parts.append((set(inside[:1]), words(rule)))
    return names, parts


OBT_KIND = {"Axm": "Axm", "abbrevPrf": "Abbreviation of a proof"}
LABELS = {"discouraged", "checked"}


def obt_blocks(text, examples):
    text = blank(STRING, blank(r"#[^\n]*", text))
    at, found = 0, []
    while True:
        start = re.compile(r"\s*([A-Za-z]\w*)").match(text, at)
        if not start:
            return found
        word = start.group(1)
        if word in ("Type", "Const"):
            end = re.compile(r"\bEnd\s*;").search(text, start.end())
            body, at = text[start.end():end.start()], end.end()
            if word == "Const":
                names, parts = const_block(body)
            else:
                name = WORD.search(body).group()
                names = type_block(body[WORD.search(body).end():], name)
                parts = [(set(names), words(body))]
            found.append(Block(names, parts, False))
            continue
        end = text.find(";", start.end())
        body, at = text[start.end():end], end + 1
        if word in LABELS:
            continue
        name = WORD.search(body).group()
        kind = OBT_KIND.get(word, "Def") if word not in ("Thm", "Schema") else None
        found.append(Block({name: kind} if kind else {}, [({name}, words(body))], name in examples))


def obt_files():
    files, blocks, sees = theory_files.Files(), {}, {}
    for folder in ("program", "texts", "examples"):
        for path in sorted(glob.glob(os.path.join(REPO, folder, "**", "*.obt"), recursive=True)):
            sees[os.path.realpath(path)] = files.closure(path)
            for used in files.closure(path):
                if used not in blocks:
                    examples = set(re.findall(r"^[ \t]*(?:Example|Counterexample)[ \t]+([\w']+)", read(used), re.M))
                    found = obt_blocks(files.texts[used], examples)
                    if "/examples/" in used:
                        found = [b._replace(declares={}, example=True) for b in found]
                    elif used.endswith("_model.obt"):
                        found = [b._replace(declares={}) for b in found]
                    blocks[used] = found
    return {os.path.relpath(p, REPO): b for p, b in blocks.items()}, {os.path.relpath(p, REPO): [os.path.relpath(q, REPO) for q in c] for p, c in sees.items()}


# ---- .mktd3 and .mktd1 files ----

MKTD3 = {"definition": "Def", "member definition": "Def", "constant": "Axm", "axiom": "Axm", "abbrevFm": "Def", "abbrevTerm": "Def",
         "abbrevPrf": "Abbreviation of a proof", "lemma": "Lem", "term lemma": "Lem"}
# [WHY] The lemmas and definitions of MKTD1A are not read here: `mktd1a` has them all.
MKTD1 = {"rule": "Derived rule", "abbrevFm": "Def", "abbrevTerm": "Def", "defAlias": "Second name"}
STARTS = re.compile(r"^(?:use|theory|section|subsection|discouraged|definition|member definition|constant|axiom|abbrev\w+|rule|defAlias|"
                    r"(?:term )?(?:lemma|theorem)|scheme|type)\b", re.M)


def lined_blocks(path, kinds):
    """The declarations of a file in which each begins at the start of a line."""
    text = blank(STRING, blank(r"#[^\n]*", read(path)))
    starts = list(STARTS.finditer(text)) + [None]
    example = path.startswith("examples/")
    for m, following in zip(starts, starts[1:]):
        body = text[m.end():following.start() if following else len(text)]
        if m.group() in ("use", "theory", "section", "subsection", "discouraged", "type"):     # type NAME; is only the place of a type
            continue
        name = WORD.search(body).group()
        kind = kinds.get(m.group())
        yield Block({name: kind} if kind and not example else {}, [({name}, words(body))], example)


def lined_files(pattern, kinds, extra=()):
    """The blocks of the files, and which files each one sees by its `use` lines."""
    paths = [os.path.relpath(p, REPO) for p in sorted(glob.glob(os.path.join(REPO, pattern)))] + list(extra)
    uses = {p: [os.path.basename(u) for u in re.findall(r'^use\s+"([^"]+)"', read(p), re.M)] for p in paths}
    by_name = {os.path.basename(p): p for p in paths}

    def closure(path, seen):
        for used in uses[path]:
            if used in by_name and by_name[used] not in seen:
                closure(by_name[used], seen)
        seen.append(path)
        return seen
    return {p: list(lined_blocks(p, kinds)) for p in paths}, {p: closure(p, []) for p in paths}


# ---- what is used ----

def unused(blocks, sees):
    """[(file, kind, name, only in examples)] of the names that no part of a block uses, except those that declare them."""
    home = {}                                                     # (file, name)
    for path, bs in blocks.items():
        for b in bs:
            for name in b.declares:
                home[path, name] = b
    used, shown = set(), set()
    for path, bs in blocks.items():
        declared = {}
        for seen in sees.get(path, [path]):
            for b in blocks[seen]:
                for name in b.declares:
                    declared[name] = seen
        for b in bs:
            for own, ws in b.parts:
                for w in ws & declared.keys():
                    if not (w in own and declared[w] == path):
                        (shown if b.example else used).add((declared[w], w))
    return [(path, b.declares[name], name, (path, name) in shown) for (path, name), b in home.items() if (path, name) not in used]


# ---- systems in Standard ML ----

SML_LISTS = [                                                     # system, files, [(kind, what stands before the name, the part of the file)]
    ("NBGT", "program/nbgt", "nbgt_pedestal.ML",
     [("Def", r'\babbreviate(?:_term)?\s+"(\w+)"', None), ("Axm", r'[\[ ]\("(\w+)",', r"val axioms : .*?\n  end")]),
    ("BASE", "program/base", "base_pedestal.ML",
     [("Def", r'\babbreviate(?:_term)?\s+"(\w+)"', None), ("Axm", r'[\[ ]\("(\w+)",', r"val logic_axioms : .*?\n  end")]),
    ("BASE", "program/base", "base_inference.ML", [("Def", r'\babbreviate(?:_term)?\s+"(\w+)"', None)]),
    ("MKTDS", "program/mktds", "mktds_pedestal.ML",
     [("Def", r'[\[ ]\("(\w+)", \[', r"the definitions that the axioms.*?---- the axioms"), ("Axm", r'[\[ ]\("(\w+)",', r"---- the axioms.*?\n  *val \(\) =")]),
]


WRAPPERS = ("_axioms_used.ML", "_recorder.ML", "_rocq.ML")         # these give each rule of a pedestal once more


def sml_rules(folder, pedestal):
    """The rules of a pedestal, the functions of its signature that give a theorem, which no other program of the folder names."""
    comment = re.compile(r"\(\*.*?\*\)", re.S)
    signature = re.search(r"signature \w+_PEDESTAL =\s*sig(.*?)\nend", blank(comment, read(f"{folder}/{pedestal}")), re.S).group(1)
    rules = [name for name, kind in re.findall(r"\bval (\w+) :(.*?)(?=\bval\b|\Z)", signature, re.S) if re.search(r"(->|^)\s*thm\s*$", kind)]
    others = set()
    for path in glob.glob(os.path.join(REPO, folder, "*.ML")):
        if not path.endswith((pedestal, *WRAPPERS)):
            others |= words(blank(STRING, blank(comment, read(path))))
    return [(f"{folder}/{pedestal}", "Rul", name, False) for name in rules if name not in others]


def sml_unused():
    found = collections.defaultdict(list)
    for system in ("BASE", "NBGT", "MKTDS"):
        found[system] += sml_rules(f"program/{system.lower()}", f"{system.lower()}_pedestal.ML")
    for system, folder, file, lists in SML_LISTS:
        path = f"{folder}/{file}"
        source = read(path)
        text = blank(re.compile(r"\(\*.*?\*\)", re.S), source)
        counts = collections.Counter()
        for p in glob.glob(os.path.join(REPO, folder, "**", "*.ML"), recursive=True) + glob.glob(os.path.join(REPO, folder, "*.mktds")):
            if "/site/" not in p:
                counts.update(WORD.findall(blank(re.compile(r"\(\*.*?\*\)", re.S), read(p))))
        for kind, pattern, part in lists:
            place = re.search(part, source, re.S) if part else None
            start, end = place.span() if place else (0, len(text))
            for m in re.compile(pattern).finditer(text, start, end):
                value = re.search(r"\bval (\w+) =\s*$", text[:m.start()])
                if counts[m.group(1)] < 2 and (not value or counts[value.group(1)] < 2):
                    found[system].append((path, kind, m.group(1), False))
    return found



# ---- MKTD1A, from the loaded library ----

def mktd1a_facts(out):
    """Lets tools/unused_names.ML write what each entry of MKTD1A uses."""
    heap = os.path.join(REPO, "tools", "heap_debug.sh")

    def state():
        return subprocess.run(["bash", heap, "status"], capture_output=True, text=True, check=True).stdout.strip()
    if not state().startswith("current: "):
        subprocess.run(["bash", heap, "save"], check=True, stdout=subprocess.DEVNULL)
    load = f"val () = PolyML.SaveState.loadState {sml_string(state().removeprefix('current: '))};"
    script = os.path.join(REPO, "tools", "unused_names.ML")
    run = f'val unused_names_output = {sml_string(out)}; val () = PolyML.use {sml_string(script)};'
    done = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "3300", "--eval", load, "--eval", run], cwd=os.path.join(REPO, "program"),
                          stdin=subprocess.DEVNULL, capture_output=True, text=True, check=False)
    if done.returncode:
        sys.exit("tools/unused_names.ML: " + (done.stdout + done.stderr)[-1500:])


def mktd1a_unused(facts, sources, rules):
    """[(what, names)] from the lines of facts (their form: tools/unused_names.ML); sources: the words of the library's files; rules: of the pedestal."""
    kinds, symbols, used, shows, steps = {}, {}, set(), collections.defaultdict(set), set()
    for line in facts.splitlines():
        word, name, *rest = line.split("\t")
        other = rest[0] if rest else ""
        if word == "rule":
            steps.add(name)
        elif word == "entry":
            kinds.setdefault(name, other)
        elif word == "symbol":
            symbols[name] = other
        elif word == "shows":
            shows[other].add(name)
        elif name != other:                                       # cites; and `same`: a lemma that is the proof of a theorem
            used.add(other)
    used |= {name for name, symbol in symbols.items() if shows[symbol] - {name}}
    found = [n for n in kinds if kinds[n] != "Thm" and n not in used]
    written = [n for n in found if n in sources]
    return [("Rul", [r for r in rules if f"P{r}_prf" not in steps]), ("Def", [n for n in found if kinds[n] == "Def"]), ("Axm", [n for n in found if kinds[n] == "Axm"]),
            ("Lem", [n for n in written if kinds[n] == "Lem"]),
            ("Lem, made by a program, so its name stands in no file", [n for n in found if kinds[n] == "Lem" and n not in sources])]


# ---- the list ----

def lines_of(what, names):
    return textwrap.wrap(f"{what}: " + ", ".join(names), 150, initial_indent="  ", subsequent_indent="      ", break_long_words=False,
                         break_on_hyphens=False)


def section(title, rows):
    """rows: (file, kind, name, only in examples)."""
    groups = collections.defaultdict(list)
    for path, kind, name, shown in rows:
        groups[path, kind].append(name + (" (only in examples)" if shown else ""))
    out, last = [f"== {title}: {len(rows)}"], None
    for (path, kind), names in groups.items():
        if path != last:
            out.append(path)
            last = path
        out += lines_of(kind, names)
    return out


MKTD1A = "== MKTD1A, from its loaded library"
CORE = "program/mktd3/theories/mktd3_types.obt"                   # the rules of MKTD3; `prop` is Prop in a .mktd3 file


def build(mktd1a):
    """The text of the list. mktd1a: its section, as lines."""
    blocks, sees = obt_files()
    rows = [r for r in unused(blocks, sees) if r[2] != "main"]
    mktd3 = lined_files("program/mktd3/theories/*.mktd3", MKTD3, ["examples/" + os.path.basename(p) for p in glob.glob(os.path.join(REPO, "examples", "*.mktd3"))])
    in_mktd3 = {w.lower() for bs in mktd3[0].values() for b in bs for _, ws in b.parts for w in ws}
    core = [r for r in rows if r[0] == CORE and r[2].lower() not in in_mktd3]
    rows = [r for r in rows if r[0] != CORE]
    sml = sml_unused()
    out = [HEAD]
    for title, chosen in (
            ("Systems given as theory files", [r for r in rows if re.fullmatch(r"program/obt/(?!obt_type_checker)\w+\.obt", r[0])]),
            ("MKTD3", core + unused(*mktd3)),
            ("BASE, NBGT and MKTDS", sml["BASE"] + sml["NBGT"] + sml["MKTDS"]),
            ("The libraries in texts/", [r for r in rows if r[0].startswith("texts/")]),
            ("Programs written as theory files", [r for r in rows if re.match(r"program/obt/(obt_type_checker|\w+/)", r[0])]),
            ("MKTD1A, abbreviations and derived rules of its files", unused(*lined_files("program/mktd1/theories/*.mktd1", MKTD1)))):
        out += section(title, chosen) + [""]
    return "\n".join(out + mktd1a) + "\n"


def main():
    parser = argparse.ArgumentParser(description="List the names that nothing refers to.")
    parser.add_argument("--mktd1a", action="store_true", help="MKTD1A too (Poly/ML)")
    args = parser.parse_args()
    if args.mktd1a:
        with tempfile.TemporaryDirectory() as folder:
            out = os.path.join(folder, "facts")
            mktd1a_facts(out)
            with open(out, encoding="utf-8") as f:
                facts = f.read()
        texts = [read(p) for p in glob.glob(os.path.join(REPO, "program", "mktd1", "**", "*.*"), recursive=True)
                 if p.endswith((".ML", ".mktd1")) and "/site/" not in p]
        rules = re.findall(r"^(?!A\d+\t|\w+Ax\t|Thm\t)(\w+)\t", read("docs/reference/proof_constructors.tsv"), re.M)     # without the axioms and the citation
        groups = mktd1a_unused(facts, words("\n".join(texts)), rules)
        mktd1a = [f"{MKTD1A}: {sum(len(names) for _, names in groups)}"]
        for what, names in groups:
            mktd1a += lines_of(f"{what} ({len(names)})", names) if names else []
    else:
        with open(OUT, encoding="utf-8") as f:
            mktd1a = (MKTD1A + f.read().split(MKTD1A, 1)[1]).splitlines()
    text = build(mktd1a)
    with open(OUT, "w", encoding="utf-8") as f:
        f.write(text)
    print(OUT + ": " + ", ".join(line[3:] for line in text.splitlines() if line.startswith("== ")))


if __name__ == "__main__":
    main()
