#!/usr/bin/env python3
"""./obelisk check without a file (tools/check_changes.py): which provers changed, and which tests load them."""
import subprocess
import sys
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO))
from tools import check_changes  # noqa: E402


class CheckChanges(unittest.TestCase):
    def test_provers(self):
        self.assertEqual(check_changes.provers(["README.md", "texts/analysis/order.obt", "program/mktd3/site/export_MKTD3.ML",
                                                "program/mktd3/README.md"]), [])
        self.assertEqual(check_changes.provers(["program/base/theories/sets.base", "program/mktd3/pedestal/dependent_syntax.ML",
                                                "program/shared/libs/notation.ML"]), ["base", "mktd3", "shared"])
        # Every folder that has a pedestal is a prover.
        found = {p.relative_to(REPO / "program").parts[0] for p in (REPO / "program").rglob("*pedestal*")}
        self.assertLessEqual(found - {"experiments"}, set(check_changes.PROVERS))

    def test_slices(self):
        names = [p.stem for p in check_changes.slices(["mktd3"])[0]]
        self.assertIn("slice_e_mktd3_formation_rules", names)
        self.assertNotIn("slice_h_refusals", names)
        self.assertIn("slice_h_refusals", [p.stem for p in check_changes.slices(["mktd1"])[0]])
        self.assertEqual(check_changes.slices(["base"]), ([], []))

    def test_users(self):
        self.assertIn(str(REPO / "texts/integration/tonelli.obt"), check_changes.users(["texts/integration/base.obt"]))
        self.assertEqual(check_changes.users(["README.md"]), [])

    def test_list(self):
        shown = subprocess.run([str(REPO / "obelisk"), "check", "--list", "--base", "HEAD"], capture_output=True, text=True)
        self.assertIn(shown.returncode, (0, 3), shown.stderr)
        self.assertRegex(shown.stdout, "Nothing has changed|tools/changed_checks.py")
        unknown = subprocess.run([str(REPO / "obelisk"), "check", "--base", "no-such-branch"], capture_output=True, text=True)
        self.assertEqual(unknown.returncode, 2)


if __name__ == "__main__":
    unittest.main()
