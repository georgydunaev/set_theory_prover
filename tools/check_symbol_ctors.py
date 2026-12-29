#!/usr/bin/env python3
"""Gate check (#8102 item 6, #162): what the hand-written texts of the symbol pages say about the constructors is
compared with the sources.

1. Every constructor, value or entry cited is defined.
2. "C of T": C is a constructor in typetheory.ML and T is the type of its argument there.
3. "C in datatype D": D has the constructor C. "[in datatype D" speaks of the name before the bracket.
4. The arguments of a row name the letters of its formation rule, with the same sorts.
5. Every bracket in a hover text of the symbol tables (shared/html/html_common.ML) is closed (#172).

[WHY] SML has no reflection, so the per-symbol constructor strings cannot be produced from the
datatypes at run time. This check reads the datatype sources instead and fails the gate when a
cited name does not exist (EFun, EIfDep, ELet, EQuote were once cited without existing).
"""
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
REGISTRY = REPO / "program" / "mktd1/site/symbol_ontology_registry.ML"
SOURCES = [
    "program/mktd1/pedestal/typetheory.ML",
    "program/mktd3/pedestal/dependent_syntax.ML",
    "program/mktd1/pedestal/01_core_ast.ML",
    "program/mktd1/pedestal/02_globvars.ML",
]
# Tokens of the citation shape that are English or notation in the prose, not SML names.
PROSE = {"CIF", "ELSE", "EXP", "PA", "FI", "FACTBOOK", "FFI", "FV", "CH"}
CITED = re.compile(r"\b(?:Cp|Tp|Ip|Ap|Op|Ty|Ctx|Lo|H|E|X|P|F|C)[A-Z][A-Za-z0-9_]*\b")
DEFINED = [
    re.compile(r"(?:\||=)\s*([A-Z][A-Za-z0-9_]*)\b"),          # datatype constructors
    re.compile(r"\b(?:val|fun)\s+([A-Z][A-Za-z0-9_]*)\b"),     # aliases (HPFFI, FFFI, ...)
    re.compile(r"\bdatatype\s+(?:\([^)]*\)\s*|'\w+\s+)?([A-Za-z][A-Za-z0-9_]*)"),
    re.compile(r"\btype\s+(?:\([^)]*\)\s*|'\w+\s+)?([A-Za-z][A-Za-z0-9_]*)"),
]


def strip_comments(text: str) -> str:
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("(*", i):
            depth, i = depth + 1, i + 2
        elif text.startswith("*)", i) and depth:
            depth, i = depth - 1, i + 2
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


TYPES = "program/mktd1/pedestal/typetheory.ML"
DATATYPE = re.compile(r"\b(?:datatype|and)\b\s*(?:\([^()]*\)|'\w+)?\s*(\w+)\s*=(.*?)(?=\band\b|;)", re.S)
CONSTRUCTOR = re.compile(r"\s*(\w+)(?:\s+of\b(.*))?", re.S)
LETTERS = {"valpha": "<g_math_bold_small_alpha>", "vbeta": "<g_math_bold_small_beta>",
           "vphi": "<g_math_bold_small_phi>", "vpsi": "<g_math_bold_small_psi>"}


def plain(ty: str) -> str:
    """A type without spaces and parentheses: enough to compare the products and lists of typetheory.ML."""
    return re.sub(r"[\s()]", "", ty)


def datatypes(source: str):
    """The constructors: name -> [(datatype, type of the argument)], and the names of the datatypes."""
    constructors, names = {}, set()
    for name, body in DATATYPE.findall(strip_comments(source)):
        names.add(name)
        for alternative in body.split("|"):
            constructor, argument = CONSTRUCTOR.match(alternative).groups()
            constructors.setdefault(constructor, []).append((name, plain(argument or "")))
    return constructors, names


def text_of(expression: str) -> str:
    """The text that an SML string expression builds; a named character g_x becomes <g_x>."""
    out = []
    for literal, name in re.findall(r'"((?:[^"\\]|\\.)*)"|\b([gs]_\w+|name\w+)', expression):
        out.append(literal.replace('\\"', '"') if not name else f"<{name}>")
    return "".join(out)


def argument_type(rest: str) -> str:
    """The type at the start of rest: up to its closing parenthesis, or to the punctuation behind it."""
    depth = 0
    for i, c in enumerate(rest):
        depth += (c == "(") - (c == ")")
        if depth < 0 or c in "[:;,<" or rest.startswith((" in ", " and "), i):
            return plain(rest[:i])
    return plain(rest)


def wrong_statements(text: str, constructors, names, defined, type_variables):
    """What text says about constructors and is false."""
    for name in re.findall(r"\b(?:U[A-Z][a-z]\w*|\w+_(?:def_entry|cert))\b", text):
        if name not in defined and "CH" + name not in defined:   # UPair is the head that CHUPair builds
            yield f"{name} is not defined"
    for name in re.findall(r"(?<![\w>])'\w+", text):
        if "sion" in text or " of " in text:
            if name not in type_variables:
                yield f"the type variable {name} is not in {TYPES}"
    for m in re.finditer(r"\b([A-Z]\w*) of (?=['(A-Z])", text):
        name, said = m.group(1), argument_type(text[m.end():])
        if name in constructors:
            if said not in [ty for _, ty in constructors[name]]:
                yield f"{name} of {said}: the type is {constructors[name][0][1] or 'none, it takes no argument'}"
        elif CITED.fullmatch(name):
            yield f"{name} of {said}: {name} is no constructor"
    for m in re.finditer(r"([\w, ()\[]*?)\bin (?:datatype )?(\w+)", text):
        before, datatype = m.groups()
        if "in datatype " not in m.group(0) and not re.fullmatch(r"\w+_p", datatype):
            continue
        if datatype not in names:
            yield f"there is no datatype {datatype}"
            continue
        named = re.search(r"((?:\w+, )*\w+) $", before)
        if named:
            cited = named.group(1).split(", ")
        else:   # the bracket "[in datatype D": the constructor or value whose name stands last before it
            cited = [n for n in re.findall(r"\b[A-Z]\w*", text[:m.start(2)])
                     if n in constructors or (CITED.fullmatch(n) and not re.match("T[A-Z]", n))][-1:]
        for name in cited:
            if datatype not in [d for d, _ in constructors.get(name, [])]:
                yield f"{name} is not in datatype {datatype}"


def letters_of(rule: str):
    """The letters of the premises of a rule with their sorts, as they stand in the texts: "x : Class.Expression"."""
    out = [LETTERS.get(v, v[1:]) + " : " for v in re.findall(r"\bis_(?:variable|formula) (v\w+)", rule)]
    out += [f"{e} : {sort}.Expression" + ".Expression" * twice.count("addexpr")
            for e, twice, sort in re.findall(r'\bis_expression "(\w+)" \((addexpr \()?expression_of "(\w+)"', rule)]
    classes = re.findall(r'\bis_class "(\w+)"', rule)
    for symbol in re.findall(r'\b(?:operation|predicate|predicate_after) "\w+" \[([^\]]*)\]', rule):
        classes += re.findall(r'"(\w+)"', symbol)
    for relation in re.findall(r'\brelation .*\("(\w+)", "(\w+)"\)', rule):
        classes += relation
    return out + [f"{x} : Class.Expression" for x in classes]


def check_statements():
    source = (REPO / TYPES).read_text(encoding="utf-8")
    constructors, names = datatypes(source)
    type_variables = set(re.findall(r"'\w+", strip_comments(source)))
    defined = set(constructors) | names
    for path in sorted((REPO / "program/mktd1").glob("*/*.ML")):
        if path.parent.name in ("pedestal", "library", "tactics", "main"):
            defined.update(re.findall(r"\b(?:val|fun|and)\s+(\w+)", path.read_text(encoding="utf-8")))
    said = []
    for number, line in enumerate((REPO / "program/mktd1/site/symbol_pages.ML").read_text(encoding="utf-8").split("\n"), 1):
        said.append((f"symbol_pages.ML:{number}", text_of(line)))
    registry = REGISTRY.read_text(encoding="utf-8")
    rows = registry[registry.index("val rows : row list"):registry.index("fun find slug")]
    for row in re.split(r"\n(?=    \S.*\bslug = )", rows)[1:]:
        slug = re.search(r'slug = "([^"]*)"', row).group(1)
        constructor = re.search(r"^     constructor = (.*),$", row, re.M)
        arguments = text_of(re.search(r"^     arguments = (.*),$", row, re.M).group(1))
        if constructor:
            said.append((slug, text_of(constructor.group(1))))
        rule = row[:constructor.start() if constructor else row.index("arguments = ")]
        for letter in letters_of(rule):
            if not re.search(rf"(?<![\w>]){re.escape(letter)}(?!\\.Expression)", arguments):
                yield f"{slug}: the rule has the premise {letter.strip(' :')}, the arguments are \"{arguments}\""
    for place, text in said:
        for wrong in wrong_statements(text, constructors, names, defined, type_variables):
            yield f"{place}: {wrong}"


TABLES = REPO / "program" / "shared/html/html_common.ML"
CLOSED_BY = {")": "(", "]": "[", "}": "{"}


def unbalanced(text: str) -> bool:
    opened = []
    for c in text:
        if c in CLOSED_BY.values():
            opened.append(c)
        elif c in CLOSED_BY and (not opened or opened.pop() != CLOSED_BY[c]):
            return True
    return bool(opened)


def check_hover_texts(source: str):
    """The rows (symbol, address, hover text, LaTeX) of the tables stand on one line each."""
    for table in ("shared_word_symbols", "shared_utf8_operators"):
        start = source.index(f"val {table} ")
        rows = re.findall(r"^  (\((?!\*).*)$", source[start:source.index("\n]", start)], re.M)
        if not rows:
            yield f"{table}: no rows found"
        for row in rows:
            m = re.fullmatch(r'\((.*?),\s*"[^"]*\.html",\s*(.*),\s*"(?:[^"\\]|\\.)*"\),?', row)
            if not m:
                yield f"{table}: the row cannot be read: {row}"
            elif unbalanced(text_of(m.group(2))):
                yield f"{table}, {m.group(1)}: a bracket of the hover text is not closed: {text_of(m.group(2))}"


def main() -> int:
    defined = set()
    for rel in SOURCES:
        src = strip_comments((REPO / rel).read_text(encoding="utf-8"))
        for pat in DEFINED:
            defined.update(pat.findall(src))
    strings = re.findall(r'"((?:[^"\\]|\\.)*)"', REGISTRY.read_text(encoding="utf-8"))
    cited = {t for s in strings for t in CITED.findall(s)} - PROSE
    pages = strip_comments((REPO / "program/mktd1/site/symbol_pages.ML").read_text(encoding="utf-8"))
    literals = re.findall(r'"((?:[^"\\]|\\.)*)"', pages)
    cited.update(name for literal in literals for name in re.findall(r"\b(?:CH|Cp|Tp)[A-Z]\w*", literal))
    missing = sorted(cited - defined)
    if missing:
        print("Symbol documentation cites names absent from the pedestal sources:")
        for name in missing:
            print("  " + name)
    wrong = list(dict.fromkeys(check_statements()))
    if wrong:
        print("Symbol documentation contradicts the pedestal or the formation rule:")
        for line in wrong:
            print("  " + line)
    hover = list(check_hover_texts(TABLES.read_text(encoding="utf-8")))
    if hover:
        print("Hover texts of the symbol tables are wrong:")
        for line in hover:
            print("  " + line)
    if missing or wrong or hover:
        return 1
    print(f"OK: {len(cited)} cited pedestal names all defined; constructors, types and letters agree; brackets of hover texts closed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
