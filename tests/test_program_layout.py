"""program/ layout: which folder may load which (program/README.md, "Layers").

A file under program/ names the files it loads as string literals ("mktd3/kernel/x.ML" or
"program/mktd3/kernel/x.ML"); every such name that is a tracked file is a load. Comments are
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
    "obt": set(),                          # independent of every kernel
    "nbgt": {"shared"},
    "base": {"shared"},
    "mktd1": {"shared"},
    "zfct": {"shared", "obt"},             # its pages are read from obt/zfct.obt by the checker
    "rocq": {"shared", "obt"},
    "lean": {"shared", "obt"},
    "mktd3": {"shared", "mktd2"},          # mktd3/site labels MKTD2 records (see README)
    "mktd2": {"shared", "mktd3"},          # MKTD2 is a classification of MKTD3 records
    "bridge": {"shared", "mktd1", "mktd3"},
    "site": None,                          # cross-system pages: anything
    "experiments": {"shared", "mktd3"},
    "": None,                              # program/all_obelisk_modules.ML
}
# [WHY] Known crossings, each to be removed (ticket "remove the three layer exceptions"); no new
# entry may be added here: move the code to the right layer instead.
EXCEPTIONS = {
    ("mktd1/site/MKTD1_html_generator.ML", "site/export_certificates_and_bundles.ML"),
    ("mktd1/site/mktd1_symbol_index.ML", "site/symbol_pages.ML"),
    ("mktd3/assistant.ML", "bridge/variant_bridge.ML"),
}


def folder(rel):
    return rel.split("/", 1)[0] if "/" in rel else ""


def tracked():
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
            if allowed is None or dst == src or dst in allowed or (rel, dep) in EXCEPTIONS:
                continue
            bad.append("%s loads %s (%s may not load %s)" % (rel, dep, src or "program/", dst))
    return bad


class ProgramLayout(unittest.TestCase):
    def test_top_folders_are_in_the_table(self):
        tops = {folder(f) for f in tracked()}
        self.assertEqual(sorted(tops - set(ALLOWED)), [])

    def test_each_folder_loads_only_what_it_may(self):
        self.assertEqual(violations(), [])

    def test_exceptions_are_still_needed(self):
        files = set(tracked())
        stale = [e for e in EXCEPTIONS if e[0] not in files or e[1] not in loads(e[0], files)]
        self.assertEqual(stale, [], "delete these entries of EXCEPTIONS")

    def test_each_system_has_a_readme(self):
        for system in ("nbgt", "base", "mktd1", "mktd2", "mktd3"):
            self.assertTrue(os.path.isfile(os.path.join(ROOT, "program", system, "README.md")), system)


if __name__ == "__main__":
    unittest.main()
