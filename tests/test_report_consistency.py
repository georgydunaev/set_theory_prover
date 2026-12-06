"""Regressions for cross-repository report freshness and recursion scope."""
import contextlib
import tempfile
import io
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import check_references as checker
import evidence_register
import kernel_pass


class ReportConsistency(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.directory = Path(tmp.name)
        self.sources = dict(dirty=False, commit="same", source_sha256="original")
        for name in kernel_pass.REPORTS:
            (self.directory / name).write_text("{}")
        kernel_pass.atomic_json(self.directory / "REPORT_FINGERPRINT.json",
                                kernel_pass.report_snapshot(self.directory, self.sources))
        kernel_pass.atomic_json(self.directory / "KERNEL_PASS.json",
                                dict(self.sources, schema=kernel_pass.SCHEMA, mode="full"))

    def check_rejected(self, sources, reason):
        with patch.object(checker, "DB", str(self.directory / "theory_db.json")), \
             patch.object(kernel_pass, "snapshot", return_value=sources), \
             contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertEqual(checker.main(), 1)
        self.assertIn(reason, output.getvalue())

    def test_changed_definition_rejects_old_report(self):
        self.check_rejected(dict(self.sources, source_sha256="changed"), "source fingerprint changed")

    def test_missing_certificate_rejected(self):
        (self.directory / "KERNEL_PASS.json").unlink()
        self.check_rejected(self.sources, "KERNEL_PASS.json")

    def test_mktd2_evidence_respects_local_opens(self):
        source = self.directory / "mixed.ML"
        source.write_text('''
            val domain = TSet
            val message = "open DependentSyntax TTree"
            (* DependentSyntax.TList *)
            val example = let open DependentSyntax in (TNat, Other.TProp) end
            val after = TClass
            val qualified = DependentSyntax.Succ
        ''')
        names = evidence_register.dependent_syntax_names(evidence_register.source_code(source))
        self.assertEqual(names, {"TNat", "Succ"})

    def test_recursion_release_preserves_conditional_scope(self):
        source = (ROOT / 'program/html_generator.ML').read_text()
        self.assertNotIn('Formalized and verified the NBG/MK Transfinite Recursion Theorem', source)
        self.assertIn('These results do not construct a global recursion witness.', source)
        self.assertIn('Entries 3.124 and 3.125 derive approximation coherence and uniqueness for class functions with domain On.', source)

    def test_sequent_slot_letters_are_quoted(self):
        # D1 (docs/PLAN_7_QUOTED_SEQUENT.md): a letter in a sequent slot is stored @Fm.Expression.
        slots = checker.plain_slot_letters
        self.assertEqual(slots('(\U0001d618,[]⊢[\U0001d6d7@Fm])'), ['[\U0001d6d7@Fm]'])
        self.assertEqual(slots('(\U0001d618,[[a@Fm],⟦[b@Fm.Expression]⟧]⊢[c@Fm.Expression])'),
                         ['[a@Fm]'])
        self.assertEqual(slots('(\U0001d618,[G@Ctx.Expression]⊢[c@Fm.Expression])'), [])
        self.assertEqual(slots('([P@Fm]∧(\U0001d618,[]⊢⟦[P@Fm.Expression]⟧))'), [])


if __name__ == '__main__':
    unittest.main()
