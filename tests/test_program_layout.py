"""program/ layout: which folder may load which (program/README.md, "Layers").

A file under program/ names the files it loads as string literals ("mktd3/pedestal/x.ML" or
"program/mktd3/pedestal/x.ML"); every such name that is a tracked file is a load. Comments are
skipped. The rule keeps each system separate: a system loads only itself and shared/.
"""
import os
import re
import subprocess
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# [WHY] One table: the folder of the loading file -> folders it may load (itself always).
ALLOWED = {
    "shared": set(),
    "obt": set(),                          # independent of every pedestal
    "nbgt": {"shared"},
    "base": {"shared"},
    "mktds": {"shared", "base"},           # replays the proofs of BASE and checks each step again
    "mktd1": {"shared"},
    "mktd1b": {"shared", "obt"},           # its pages are read from obt/mktd1b.obt
    "zfct": {"shared", "obt"},             # its pages are read from obt/zfct.obt by the type checker
    "rocq": {"shared", "obt"},
    "lean3": {"shared", "obt"},
    "lean4": {"shared", "obt"},
    "hott": {"shared", "obt"},
    "dihott": {"shared", "obt"},
    "antt": {"shared", "obt"},
    "hiobtt": {"shared", "obt"},
    "cuagda": {"shared", "obt"},
    "simplextt": {"shared", "obt"},
    "isabelle": {"shared", "obt"},
    "metamath": {"shared", "obt"},
    "mktd3": {"shared", "mktd2", "obt"},   # the labels name MKTD2 records (see README); the pages are read from MKTD3.obt by the type checker
    "mktd2": {"shared", "mktd3"},          # MKTD2 is a classification of MKTD3 records
    "bridge": {"shared", "mktd3"},
    "site": None,                          # cross-system pages: anything
    "experiments": {"shared", "mktd3", "obt"},
    "": None,                              # program/all_obelisk_modules.ML
}


def folder(rel):
    return rel.split("/", 1)[0] if "/" in rel else ""


def tracked():
    # [WHY] The gate runs a test again when a folder that it listed has a new file (tools/step_memory.py); it does not see
    # what git lists. So the folders are listed here too.
    for _ in os.walk(os.path.join(ROOT, "program")):
        pass
    out = subprocess.run(["git", "-C", ROOT, "ls-files", "program"], capture_output=True,
                         text=True, check=True).stdout.split()
    return [f[len("program/"):] for f in out]


def loads(rel, files):
    text = open(os.path.join(ROOT, "program", rel), encoding="utf-8", errors="replace").read()
    text = re.sub(r"\(\*.*?\*\)", "", text, flags=re.S)
    found = set()
    for s in re.findall(r'"((?:program/)?[A-Za-z0-9_/]+\.ML)"', text):
        s = s[len("program/"):] if s.startswith("program/") else s
        if s in files and s != rel:
            found.add(s)
    return found


def violations():
    files = set(tracked())
    bad = []
    for rel in sorted(f for f in files if f.endswith(".ML")):
        src = folder(rel)
        if src not in ALLOWED:
            bad.append("%s: folder %r is not in the layout table" % (rel, src))
            continue
        allowed = ALLOWED[src]
        for dep in sorted(loads(rel, files)):
            dst = folder(dep)
            if allowed is None or dst == src or dst in allowed:
                continue
            bad.append("%s loads %s (%s may not load %s)" % (rel, dep, src or "program/", dst))
    return bad


class ProgramLayout(unittest.TestCase):
    def test_top_folders_are_in_the_table(self):
        tops = {folder(f) for f in tracked()}
        self.assertEqual(sorted(tops - set(ALLOWED)), [])

    def test_each_folder_loads_only_what_it_may(self):
        self.assertEqual(violations(), [])

    def test_each_system_has_a_readme(self):
        for system in ("nbgt", "mktds", "base", "mktd1", "mktd2", "mktd3"):
            self.assertTrue(os.path.isfile(os.path.join(ROOT, "program", system, "README.md")), system)


if __name__ == "__main__":
    unittest.main()
