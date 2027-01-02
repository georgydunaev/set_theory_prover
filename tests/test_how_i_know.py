#!/usr/bin/env python3
"""
tests/test_how_i_know.py -- the comments [HOW I KNOW] of program/ name evidence that exists.

Such a comment answers "how do I know it?" for a claim in the code. It names files by their path in this repository, and
after a file, in quotation marks, names or phrases that occur in it: a test, a theorem, a label of a paper. Without a file
it has to say "Not checked" or "Not proved".
[WHY] Only the names are looked up. Whether the evidence supports the claim is for the reader to judge.

Usage:  python3 tests/test_how_i_know.py
"""
import os
import re
import subprocess
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MARK = "[HOW I KNOW]"
# up to the end of the comment in Standard ML, to the next paragraph or to another mark
COMMENT = re.compile(re.escape(MARK) + r"(.*?)(?=\*\)|\n\s*\n|\[WHY\]|\[HOW I KNOW\]|\Z)", re.S)
PART = re.compile(r'(?P<file>(?:[\w.?-]+/)+[\w.-]+\.[A-Za-z0-9]+)|"(?P<text>[^"]*)"')


def read(path):
    """The text of a file of the repository, with single spaces; None if there is no such file."""
    full = os.path.join(ROOT, path)
    if not os.path.isfile(full):
        return None
    with open(full, encoding="utf-8") as file:
        return " ".join(file.read().split())


def problems(source, read=read):
    """(line, what is wrong) for the comments [HOW I KNOW] in `source`."""
    for comment in COMMENT.finditer(source):
        line = source.count("\n", 0, comment.start()) + 1
        name = content = None
        for part in PART.finditer(comment[1]):
            if part["file"]:
                name, content = part["file"], read(part["file"])
                if content is None:
                    yield line, f"no file {name}"
            elif name is None:
                yield line, f'no file is named before "{part["text"]}"'
            elif content is not None and " ".join(part["text"].split()) not in content:
                yield line, f'"{part["text"]}" is not in {name}'
        if name is None and not re.search(r"\bNot (checked|proved)\b", comment[1]):
            yield line, 'names no file and does not say "Not checked"'


class HowIKnow(unittest.TestCase):
    def test_evidence_exists(self):
        files = subprocess.run(["git", "-C", ROOT, "grep", "-lzF", MARK, "--", "program"], capture_output=True, text=True).stdout
        names = [name for name in files.split("\0") if name]
        self.assertTrue(names, "no comment found")
        wrong = []
        for name in names:
            with open(os.path.join(ROOT, name), encoding="utf-8") as file:
                wrong += [f"{name}:{line}: {what}" for line, what in problems(file.read())]
        self.assertEqual(wrong, [], "\n" + "\n".join(wrong))

    def test_finds_wrong_names(self):
        texts = {"a/b.tex": "the lemma lem:x here"}
        for comment, expected in (('a/b.tex, "lem:x", "lemma\n  lem:x". *) "other"', []),
                                  ("Not checked. *)", []),
                                  ('a/b.tex, "lem:y". *)', ['"lem:y" is not in a/b.tex']),
                                  ("a/c.tex. *)", ["no file a/c.tex"]),
                                  ("it is clear. *)", ['names no file and does not say "Not checked"'])):
            self.assertEqual([what for _, what in problems(f"(* {MARK} {comment}", texts.get)], expected, comment)


if __name__ == "__main__":
    unittest.main()
