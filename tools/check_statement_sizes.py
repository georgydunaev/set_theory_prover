#!/usr/bin/env python3
"""No statement of an outline has more than LIMIT symbols (operator, 2026-12-24).

A symbol is a name, a number or one sign, as the outline shows it; parentheses and commas count, spaces and
comments (# ...) do not. Every entry counts: definition, axiom, rule, theorem, lemma, type. The size of an entry is that
of its largest statement: each equation under "where" is a statement of its own; each rule of a type or a connective is an entry, such as Sum.intro.1. Read are the generated files SYSTEM_outline.txt, and
SYSTEM_library.json for a system without one.

tests/oversized_statements.txt names the entries that were too large when the limit was set. [WHY] So a new one is
found at once. The list only gets shorter: a name in it whose statement is small now, or gone, is reported too.

usage: python3 tools/check_statement_sizes.py [GENERATED_DIR] [--all]     --all: print the listed ones too, with sizes"""
import json
from pathlib import Path
import re
import sys

REPO = Path(__file__).resolve().parents[1]
LIMIT = 160
# a line below an entry with a rule that belongs to it: Sum.intro.1 of a type (program/obt/site/type_declarations.ML), or the comment of a
# section without a rule; impI of a connective of MKTDS
RULE = re.compile(r"  ([^\s.]+\.(?:form|intro|elim|comp|uniq)(?:\.\d+)?|[a-z]\w*[IE]\d?)  +(.*)")
KNOWN = REPO / "tests/oversized_statements.txt"
COMMENT = re.compile(r"(^|\s)#\s.*")
SYMBOL = re.compile(r"[^\W\d][\w']*|\d+|[^\s\w]")


def size(statement):
    """The symbols of the largest statement of an entry."""
    parts = [""]
    for line in statement.splitlines():
        line = COMMENT.sub("", line)
        if re.match(r"\s*(Def|where|Notation)\s", line):
            parts.append("")
        parts[-1] += line + "\n"
        if line.rstrip().endswith(" ;"):
            parts.append("")
    return max(len(SYMBOL.findall(q)) for p in parts for q in top_level(p))


def top_level(statement):
    """The parts of a statement between the "; " outside parentheses: a record has all equations of a definition in one line."""
    parts, depth = [""], 0
    for i, sign in enumerate(statement):
        depth += (sign in "([{") - (sign in ")]}")
        if sign == ";" and depth == 0 and statement[i + 1:i + 2] == " ":
            parts.append("")
        else:
            parts[-1] += sign
    return parts


def outline_statements(text):
    """(kind, name, statement) of each entry: its first line is kind and name, the indented lines are the statement."""
    entries = []
    for line in text.splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        if line[0] != " ":
            words = line.split()
            entries.append([words[0], words[2 if words[1:2] == ["Schema"] else 1], ""])
        elif RULE.match(line):
            entries.append(["Rule", RULE.match(line)[1], RULE.match(line)[2] + "\n"])
        elif entries:
            entries[-1][2] += line + "\n"
    return [tuple(e) for e in entries]


def statements(generated):
    for path in sorted(generated.glob("*_library.json")) + sorted(generated.glob("MKTD1A_outline.txt")):
        system = path.name.split("_")[0]
        outline = generated / f"{system}_outline.txt"
        if outline.exists():
            found = outline_statements(outline.read_text(encoding="utf-8"))
        else:
            found = [entry for e in json.loads(path.read_text(encoding="utf-8"))["records"]
                     for entry in [(e["kind"], e["name"], e["statement"])] + [("Rule", r["name"], r["statement"]) for r in e.get("rules", ())]]
        for kind, name, statement in found:
            yield system, kind, name, size(statement)


def known(path=KNOWN):
    return {tuple(line.split()) for line in path.read_text(encoding="utf-8").splitlines()
            if line.strip() and not line.startswith("#")}


def findings(measured, listed, limit=LIMIT):
    """(new oversized entries with their sizes, listed names that are not oversized any more)"""
    large = {}
    for system, _, name, n in measured:
        if n > limit:
            large[system, name] = max(n, large.get((system, name), 0))
    return ({k: n for k, n in large.items() if k not in listed}, sorted(listed - set(large)))


def main():
    arguments = [a for a in sys.argv[1:] if a != "--all"]
    generated = Path(arguments[0]) if arguments else REPO.parent / "obeliskproofassistant.github.io/generated"
    measured = list(statements(generated))
    if not measured:
        print(f"no outlines in {generated}")
        return 1
    new, small = findings(measured, set() if "--all" in sys.argv else known())
    for (system, name), n in sorted(new.items(), key=lambda x: -x[1]):
        print(f"{system} {name}: {n} symbols, more than {LIMIT}")
    for system, name in small:
        print(f"{system} {name}: not too large any more; delete it from {KNOWN.relative_to(REPO)}")
    return 1 if new or small else 0


if __name__ == "__main__":
    sys.exit(main())
