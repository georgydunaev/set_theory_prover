"""A name has at most one kind marker (operator, 2026-12-05: "If a name contains both e.g. def
and thm, then one needs to go").

Checked: kind-prefixed names in SML strings and SML value identifiers under program/ (MKTD1
entries, lemmas, kernel definitions, MKTD3 records). The same rule is enforced on the generated
index by one_kind_marker in program/mktd1/site/mktd1_entry_data.ML. Full words such as "axiom" or "rule"
are content, not markers.
"""
import os
import re
import unittest

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "program")
MARKERS = {"axm", "ax", "def", "thm", "lem", "rul", "stm", "pst"}
NAME = re.compile(r'(?:"|\bval\s+|\bfun\s+)((?:axm|ax|def|thm|lem|rul|stm|pst)_[A-Za-z0-9_]+)')


def markers(name):
    return sum(1 for p in name.lower().split("_") if p in MARKERS)


class OneKindMarker(unittest.TestCase):
    def test_names(self):
        bad = set()
        for d, dirs, files in os.walk(ROOT):
            dirs[:] = [x for x in dirs if x not in ("archive", "experiments", "build")]
            for f in files:
                if not f.endswith((".ML", ".sml")):
                    continue
                p = os.path.join(d, f)
                with open(p, encoding="utf-8", errors="ignore") as h:
                    for m in NAME.finditer(h.read()):
                        if markers(m.group(1)) > 1:
                            bad.add("%s: %s" % (os.path.relpath(p, ROOT), m.group(1)))
        self.assertEqual(sorted(bad), [], "names with more than one kind marker")


if __name__ == "__main__":
    unittest.main()
