#!/usr/bin/env python3
"""./obelisk check without a file (tools/check_changes.py): which provers changed, and which tests load them."""
import subprocess
import sys
import unittest
from unittest import mock
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO))
from tools import check_changes, theory_files  # noqa: E402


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
        with mock.patch.object(check_changes, "seen_change", lambda *_: True):
            self.assertIn(str(REPO / "texts/integration/tonelli.obt"), check_changes.users(["texts/integration/base.obt"]))
        self.assertEqual(check_changes.users(["README.md"]), [])

    def test_a_new_proof_makes_no_user_be_checked_again(self):
        name = "texts/differential_geometry/chart_model.obt"
        path = str(REPO / name)
        self.assertEqual(check_changes.users([name]), [])    # as it is at HEAD, or changed in nothing that others see
        signs = "texts/common/abelian_group.obt"    # a file with a Notation
        self.assertFalse(check_changes.seen_change(str(REPO / signs), theory_files.Files(), theory_files.Files()))
        text = Path(path).read_text(encoding="utf-8")

        class Edited(theory_files.Files):
            def read(self, p):
                return super().read(p) if p != path else self.edited
        for edited, change in ((text + "\n# a comment\n", False), (text + "\nThm more_here : Nat := 0 ;\n", True), (text + "\n)", True),
                               (text + "\nNotation more_signs ;\n  let two := 2 ;\nEnd ;\n", True)):
            now = Edited()
            now.edited = edited
            self.assertEqual(check_changes.seen_change(path, now, theory_files.Files()), change, edited[-60:])

    def test_list(self):
        shown = subprocess.run([str(REPO / "obelisk"), "check", "--list", "--base", "HEAD"], capture_output=True, text=True)
        self.assertIn(shown.returncode, (0, 3), shown.stderr)
        self.assertRegex(shown.stdout, "Nothing has changed|tools/changed_checks.py")
        unknown = subprocess.run([str(REPO / "obelisk"), "check", "--base", "no-such-branch"], capture_output=True, text=True)
        self.assertEqual(unknown.returncode, 2)


if __name__ == "__main__":
    unittest.main()
