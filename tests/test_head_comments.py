#!/usr/bin/env python3
"""
tests/test_head_comments.py -- the comments of the theory files in texts/ name only what exists.

Two things are looked up:
  - in the list of contents at the head of a file ("#   name args  meaning" or "# - name, name: meaning"), each
    name with an underscore or an inner capital letter must occur in the code of some theory file;
  - in every comment, each named file must be a file of this repository.
[WHY] Theorems are renamed and moved by scripts, which do not read comments. On 2027-01-02 more than 40 heads named
theorems that no longer existed. The other names in running text are not looked up: many are words of informal formulas.

Usage:  python3 tests/test_head_comments.py
"""
import glob
import os
import re
import subprocess
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HEAD_LINES = 60
ENDINGS = r"obt|mktd1|mktd3|mktds|ML|tex|md|py|txt"
ENTRY = re.compile(r"#   ([A-Za-z][A-Za-z0-9_']{3,})(?= {2,}| [A-Za-z']{1,3} )|# - ([A-Za-z0-9_', ]+):")
NAME = re.compile(r"[A-Za-z0-9_']{4,}")
FILE = re.compile(rf"[A-Za-z0-9_./-]+\.(?:{ENDINGS})\b")


def wrong_names(text, known):
    """(line, name) for each entry of the head's list of contents that is not in `known`."""
    for number, line in enumerate(text.split("\n")[:HEAD_LINES], 1):
        entry = ENTRY.match(line)
        for name in NAME.findall((entry[1] or entry[2]) if entry else ""):
            if re.search(r"[a-z][A-Z]|_", name) and name not in known:
                yield number, name


def wrong_files(text, known):
    """(line, file) for each file named in a comment whose name is not in `known`."""
    for number, line in enumerate(text.split("\n"), 1):
        for name in FILE.findall(line.partition("#")[2]):
            if os.path.basename(name) not in known:
                yield number, name


def tracked_files():
    out = subprocess.run(["git", "-C", ROOT, "ls-files"], capture_output=True, text=True).stdout
    return {os.path.basename(path) for path in out.split("\n") if path}


class HeadComments(unittest.TestCase):
    def setUp(self):
        self.texts = {}
        for folder in ("texts", "program"):
            for path in sorted(glob.glob(os.path.join(ROOT, folder, "**", "*.obt"), recursive=True)):
                with open(path, encoding="utf-8") as file:
                    self.texts[os.path.relpath(path, ROOT)] = file.read()

    def report(self, find, known):
        wrong = [f"{path}:{number}: {name}" for path, text in self.texts.items() if path.startswith("texts")
                 for number, name in find(text, known)]
        self.assertEqual(wrong, [], "the comments name what does not exist:\n" + "\n".join(wrong))

    def test_names_exist(self):
        known = set()
        for text in self.texts.values():
            known.update(re.findall(r"[A-Za-z0-9_']+", re.sub(r"#[^\n]*", "", text)))
        self.report(wrong_names, known)

    def test_files_exist(self):
        self.report(wrong_files, tracked_files())

    def test_finds_a_wrong_name(self):
        self.assertEqual(list(wrong_names("#   old_name x  says so\n#   kept_name  says so", {"kept_name"})),
                         [(1, "old_name")])
        self.assertEqual(list(wrong_files("Thm a ; # see old.obt", {"new.obt"})), [(1, "old.obt")])


if __name__ == "__main__":
    unittest.main()
