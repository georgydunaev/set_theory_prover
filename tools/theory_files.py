#!/usr/bin/env python3
"""Theory files (.obt) that use others: which files a file uses, and the verdicts that are remembered.

`use "FILE.obt";` stands alone on a line before the first block; the path starts at the directory of
the file. program/obt/obt_files.ML checks a file after the statements of the files it uses.

[WHY] A verdict is kept under a hash of the type checker and of every text that the check read, so it is
the verdict of exactly this check. `fresh` ignores what is kept. The texts are read once and passed on
as read: a file that changes meanwhile does not get the verdict of its old text.
"""
import hashlib
import json
import os
import re
import sys

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STORE = os.path.join(REPO, "build", "obt_verdicts")
CHECKER = [os.path.join(REPO, "program", "obt", name) for name in ("obt_type_checker.ML", "obt_files.ML")]
USE = re.compile(r'\s*use\s+"([^"\n]+\.obt)"\s*;\s*(#.*)?$')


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
        elif re.match(r'use\s*"', code):
            raise UseError(f'{shown}, line {i + 1}: expected use "FILE.obt"; alone on a line, before the first block')
        else:
            head = False
    return paths, "\n".join(lines)


class Files:
    """Theory files, each read once."""

    def __init__(self):
        self.texts = {}
        self.direct = {}
        self.checked = set()  # the keys of the checks made with this object

    def closure(self, path, above=()):
        """The files that `path` uses, directly or not, each after those it uses; then `path`."""
        path = os.path.realpath(path)
        if path in above:
            raise UseError("files use each other: " + " -> ".join(os.path.basename(p) for p in above + (path,)))
        if path not in self.texts:
            try:
                with open(path, encoding="utf-8") as f:
                    names, self.texts[path] = split(f.read(), path)
            except OSError as e:
                raise UseError(f"{path}: {e.strerror}" + (f" (used by {above[-1]})" if above else "")) from e
            self.direct[path] = [os.path.join(os.path.dirname(path), name) for name in names]
        order = []
        for used in self.direct[path]:
            order += [p for p in self.closure(used, above + (path,)) if p not in order]
        return order + [path]

    def whole(self, path):
        """One text without `use` lines: the files that `path` uses, then `path`."""
        return "\n".join(self.texts[p] for p in self.closure(path))

    def key(self, path):
        digest = hashlib.sha256()
        parts = []
        for source in CHECKER:
            with open(source, "rb") as f:
                parts.append(f.read())
        parts += [self.texts[p].encode() for p in self.closure(path)]
        for part in parts:
            digest.update(len(part).to_bytes(8, "big") + part)
        return digest.hexdigest()

    def rules_of_used(self, path):
        """For each file that `path` uses: the number of its rules and the names of its axioms.
        The files were checked before."""
        found = []
        for used in self.closure(path)[:-1]:
            rules = [b for b in remembered(self.key(used)) if b["kind"] == "rule"]
            found.append({"file": used, "rules": len(rules), "axioms": [b["block"] for b in rules if b["part"] == "Axiom"]})
        return found


def remembered(key):
    try:
        with open(os.path.join(STORE, key + ".json"), encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def remember(key, blocks):
    os.makedirs(STORE, exist_ok=True)
    target = os.path.join(STORE, key + ".json")
    part = f"{target}.{os.getpid()}"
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
