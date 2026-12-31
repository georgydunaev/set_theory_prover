#!/usr/bin/env python3
"""tools/theory_names.py names what two texts both declare; tools/wait_for_checks.py reads GitHub's answer."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import changed_checks, theory_names, wait_for_checks  # noqa: E402


class TheoryNames(unittest.TestCase):
    def test_report(self):
        with tempfile.TemporaryDirectory() as folder:
            paths = {}
            for name, text in {"base": "Thm shared : A;\n", "user": "use base.obt\nThm own : A;\n", "other": "Thm shared : A;\n",
                               "symbol": "Const own : A;\n"}.items():
                paths[name] = Path(folder, name + ".obt").resolve()
                paths[name].write_text(text, encoding="utf-8")
            files = mock.Mock()
            files.closure.side_effect = lambda p: [str(paths["base"]), p] if p == str(paths["user"]) else [p]
            with mock.patch.object(theory_names, "library", lambda: list(paths.values())):
                errors, notes = theory_names.report([paths["user"]], files)
                self.assertEqual((len(errors), notes), (1, []))
                self.assertIn(": own names a symbol and a statement", errors[0])
                errors, notes = theory_names.report([paths["base"]], files)
                self.assertEqual((errors, len(notes)), ([], 1))
                self.assertIn("both declare shared", notes[0])

    def test_verdict(self):
        def of(status, conclusion=None):
            return wait_for_checks.verdict([{"status": status, "conclusion": conclusion, "html_url": "address"}])[0]
        self.assertEqual([of("queued"), of("completed", "success"), of("completed", "failure"), of("completed", "cancelled")], [None, 0, 1, 2])
        self.assertIsNone(wait_for_checks.verdict([])[0])

    def test_conflict_markers(self):
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(changed_checks, "REPO", Path(folder)):
            Path(folder, "a.md").write_text("Title\n=======\n" + "<" * 7 + " HEAD\n", encoding="utf-8")
            self.assertEqual(changed_checks.conflict_markers(["a.md", "deleted.md"]), ["a.md:3"])


if __name__ == "__main__":
    unittest.main()
