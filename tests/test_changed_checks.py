#!/usr/bin/env python3
"""tools/changed_checks.py chooses the checks that fit the changed files, and names what it leaves to the gate."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import changed_checks  # noqa: E402

TEXTS = {p.stem: p.read_text(encoding="utf-8") for p in Path(__file__).parent.glob("test_*.py")}


class ChangedChecks(unittest.TestCase):
    def test_choice(self):
        def choose(*files):
            return changed_checks.choose(files, TEXTS)
        self.assertEqual(choose("README.md", "texts/analysis/order.obt"), (["texts/analysis/order.obt"], [], []))
        self.assertIn("test_theory_notation", choose("tools/theory_notation.py")[1])
        self.assertEqual(choose("tests/test_codec.py")[1], ["test_codec"])
        self.assertEqual(choose("program/base/theories/sets.base")[1:], (["test_base_pedestal", "test_base_reader", "test_open_references"], []))
        self.assertEqual(choose("program/mktds/mktds_pedestal.ML")[2], ["program/mktds/mktds_pedestal.ML"])

    def test_named_tests_exist(self):
        for tests in [changed_checks.QUICK, changed_checks.LONG, *changed_checks.BY_FOLDER.values()]:
            self.assertLessEqual(set(tests), set(TEXTS))

    def test_time_limit(self):
        self.assertEqual(changed_checks.run(["sh", "-c", "echo begun; sleep 1000 & wait"], 1), (None, "begun\n"))

    def test_no_input(self):
        self.assertEqual(changed_checks.run(["cat"], 5), (0, ""))


if __name__ == "__main__":
    unittest.main()
