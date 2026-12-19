#!/usr/bin/env python3
"""Stages 1 and 2 of docs/want/SELF_HOSTING_PLAN.md: the checker written as a theory file
(program/obt/obt_checker.obt), extracted as a program, gives the verdicts of obt_checker.ML on every
.obt file of the repository, its own file too, and on theories with faults."""

import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test_obt_checker_obt import BASE, CHECK_ERRORS, OBT_DIR, REPO_DIR, STAGE1, TEXTS, run

HELPERS = TEXTS[TEXTS.index("(* names of the reader"):TEXTS.index("fun token (C")]
OWN = os.path.join(OBT_DIR, "obt_checker.obt")


class TestObtCheckerVerdicts(unittest.TestCase):
    def same(self, files, timeout):
        out = run(HELPERS + STAGE1.replace("FILES", ", ".join('"%s"' % f for f in files)).replace("[TEXTS]", "[]"), timeout)
        self.assertEqual(out.count("SAME"), len(files), out)
        self.assertNotIn("DIFFER", out, out)

    def test_own_file(self):
        # [WHY] The extracted checker takes minutes on its own file: more than the limit of the other tests.
        self.same([OWN], 600)

    def test_files(self):
        files = sorted(os.path.join(d, f) for d in (OBT_DIR, os.path.join(REPO_DIR, "examples", "obt"))
                       for f in os.listdir(d) if f.endswith(".obt"))
        files.remove(OWN)
        self.same(files, 110)

    def test_faults(self):
        texts = ", ".join('("fault %d", "%s")' % (i, (BASE + e).replace('"', '\\"')) for i, e in enumerate(CHECK_ERRORS))
        out = run(HELPERS + STAGE1.replace("FILES", "").replace("[TEXTS]", "[" + texts + "]"))
        self.assertEqual(out.count("SAME"), len(CHECK_ERRORS), out)
        self.assertNotIn("DIFFER", out, out)


if __name__ == "__main__":
    unittest.main()
