#!/usr/bin/env python3
"""The type checker and the extractor of theory files, compiled by CakeML (#8523): they accept their own files and write themselves
again (cakeml_bootstrap.py), and the checker gives the verdicts of obt_type_checker.ML on every theory file of
program/obt, its library and examples/obt, and on a file with errors."""
import os
import shutil
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_DIR)
sys.path.insert(0, os.path.join(REPO_DIR, "program", "experiments", "cakeml"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cakeml_bootstrap as bootstrap  # noqa: E402
from test_obt_programs import WRONG  # noqa: E402
from test_obt_type_checker_obt import whole_files  # noqa: E402
from tools.theory_check import obt_verdicts  # noqa: E402


@unittest.skipUnless(os.path.exists(os.path.join(bootstrap.cakeml.CAKEML, "cake")), "no CakeML compiler (CAKEML_DIR): bash tools/install_cakeml.sh")
@unittest.skipUnless(shutil.which("gcc"), "gcc assembles and links what CakeML writes")
class TestObtCakeMLBootstrap(unittest.TestCase):
    def test_fixpoint_and_verdicts(self):
        with tempfile.TemporaryDirectory() as work:
            self.assertEqual(len(list(bootstrap.bootstrap(work))), 5)  # an error is a RuntimeError
            wrong = os.path.join(work, "wrong.obt")
            with open(wrong, "w", encoding="utf-8") as f:
                f.write(WRONG)

            def both(path):
                with open(path, encoding="utf-8") as f:
                    ours = bootstrap.output(os.path.join(work, "check"), f.read()).splitlines()
                return ours, [f"{b['block']}|{b['part']}|{b['kind']}|{b['problem'] or '-'}" for b in obt_verdicts(path)]

            paths = [*whole_files(), wrong]
            with ThreadPoolExecutor(3) as pool:
                for path, (ours, theirs) in zip(paths, pool.map(both, paths)):
                    with self.subTest(os.path.basename(path)):
                        self.assertTrue(ours)
                        self.assertEqual(ours, theirs)
            self.assertTrue(any(not line.endswith("|-") for line in ours))  # of the wrong file


if __name__ == "__main__":
    unittest.main()
