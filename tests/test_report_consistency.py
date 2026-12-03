"""Regressions for cross-repository report freshness and recursion scope."""
import contextlib
import importlib.util
import io
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import check_references as checker


class ReportConsistency(unittest.TestCase):
    def test_changed_definition_rejects_old_report(self):
        stamp = dict(schema=1, dirty=False, commit='same', source_sha256='old')
        current = dict(dirty=False, commit='same', source_sha256='changed')
        with patch.object(checker, 'read_json', return_value=stamp), \
             patch.object(checker, 'snapshot', return_value=current), \
             contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertEqual(checker.main(), 1)
        self.assertIn('Report freshness:', output.getvalue())

    def test_missing_certificate_rejected(self):
        with patch.object(checker, 'read_json', side_effect=FileNotFoundError('missing')), \
             contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(checker.main(), 1)

    def test_recursion_release_preserves_conditional_scope(self):
        source = (ROOT / 'program/html_generator.ML').read_text()
        self.assertNotIn('Formalized and verified the NBG/MK Transfinite Recursion Theorem', source)
        self.assertIn('These results do not construct a global recursion witness.', source)
        self.assertIn('MKTD1 retains approximation and graph-agreement premises.', source)


if __name__ == '__main__':
    unittest.main()
