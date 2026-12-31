"""Regressions for cross-repository report freshness and recursion scope."""
import contextlib
import json
import os
import subprocess
import tempfile
import io
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import check_references as checker
import check_notation_links
import evidence_register
import pedestal_pass


class ReportConsistency(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.directory = Path(tmp.name)
        self.sources = dict(uncommitted=False, commit="a" * 40, source_sha256="original")
        pedestal_pass.atomic_json(self.directory / "BUILD.json", {"commit": self.sources["commit"][:7]})
        for name in pedestal_pass.REPORTS:
            (self.directory / name).write_text("{}")
        pedestal_pass.atomic_json(self.directory / "REPORT_FINGERPRINT.json",
                                pedestal_pass.report_snapshot(self.directory, self.sources))
        pedestal_pass.atomic_json(self.directory / "PEDESTAL_PASS.json",
                                dict(self.sources, schema=pedestal_pass.SCHEMA, mode="full"))

    def check_rejected(self, sources, reason):
        with patch.object(checker, "DB", str(self.directory / "theory_db.json")), \
             patch.object(pedestal_pass, "snapshot", return_value=sources), \
             contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertEqual(checker.main(), 1)
        self.assertIn(reason, output.getvalue())

    def test_changed_definition_rejects_old_report(self):
        self.check_rejected(dict(self.sources, source_sha256="changed"), "source fingerprint changed")

    def test_generated_build_uses_worktree_head_and_commit_time(self):
        main = self.directory / "main"
        worktree = self.directory / "release"
        subprocess.run(["git", "init", "-q", "-b", "main", str(main)], check=True)
        for key, value in (("user.name", "Test"), ("user.email", "test@example.invalid")):
            subprocess.run(["git", "config", key, value], cwd=main, check=True)
        subprocess.run(["git", "commit", "-qm", "base", "--allow-empty"], cwd=main, check=True)
        subprocess.run(["git", "worktree", "add", "-q", "--detach", str(worktree)], cwd=main, check=True)
        stamp = "2001-02-03T04:05:06Z"
        subprocess.run(["git", "commit", "-qm", "release", "--allow-empty"], cwd=worktree, check=True,
                       env={**os.environ, "GIT_COMMITTER_DATE": stamp})
        commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=worktree, text=True).strip()
        result = subprocess.run(
            ["poly", "-q", "--error-exit"], cwd=ROOT / "program", input=(
                'use "shared/html/html_common.ML";\n'
                f'OS.FileSys.chDir {json.dumps(str(worktree))};\n'
                'val (rev, date, _, _) = get_git_build_info ();\n'
                'print (rev ^ " " ^ date ^ "\\n");\n'
            ), text=True, capture_output=True, check=True, timeout=100)
        self.assertIn(f"{commit[:7]} {stamp}", result.stdout.splitlines())

    def test_build_revision_must_identify_the_report_sources(self):
        for short_hash in ("HEAD", "a", "bbbbbbb"):
            with self.subTest(build=short_hash):
                pedestal_pass.atomic_json(self.directory / "BUILD.json", {"commit": short_hash})
                self.check_rejected(self.sources, "BUILD.json commit differs")

    def test_certified_reports_need_a_certificate(self):
        with patch.object(pedestal_pass, "snapshot", return_value=self.sources):
            pedestal_pass.check_reports(ROOT, self.directory)
            (self.directory / "PEDESTAL_PASS.json").unlink()
            with self.assertRaisesRegex(OSError, "PEDESTAL_PASS.json"):
                pedestal_pass.check_reports(ROOT, self.directory)

    def test_mktd3_evidence_respects_local_opens(self):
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
        source = (ROOT / 'program/mktd1/site/mktd1_symbol_index.ML').read_text()
        self.assertNotIn('Formalized and verified the NBG/MK Transfinite Recursion Theorem', source)
        self.assertIn('These results do not construct a global recursion witness.', source)
        self.assertIn('Entries thm_approx_coherence_on_overlap and thm_recursion_graph_unique derive approximation coherence and uniqueness for class functions with domain ON.', source)

    def test_sequent_slot_letters_are_quoted(self):
        # D1 (docs/want/plans/archive/PLAN_7_QUOTED_SEQUENT.md): a letter in a sequent slot is stored @Fm.Expression.
        slots = checker.plain_slot_letters
        self.assertEqual(slots('(\U0001d618,[]⊢[\U0001d6d7@Fm])'), ['[\U0001d6d7@Fm]'])
        self.assertEqual(slots('(\U0001d618,[[a@Fm],⟦[b@Fm.Expression]⟧]⊢[c@Fm.Expression])'),
                         ['[a@Fm]'])
        self.assertEqual(slots('(\U0001d618,[G@Ctx.Expression]⊢[c@Fm.Expression])'), [])
        self.assertEqual(slots('([P@Fm]∧(\U0001d618,[]⊢⟦[P@Fm.Expression]⟧))'), [])

    def test_symbols_of_an_outline_link_a_declaration_or_a_page(self):
        (self.directory / "proofs").mkdir()
        for name in ("notation_rule-inference", "other"):
            (self.directory / f"proofs/{name}.html").write_text("")

        def check(link, comment=False):
            link = f'<a class="sym-link" href="{link}">x</a>'
            row = f'<span class="ol-comment"># <span>a</span> {link}</span>' if comment else f"<span># a</span> {link}"
            check_notation_links.Outline(f'<span id="A"><span class="ol-num">1 </span>{row}</span>', self.directory)
        check("#A")
        check("proofs/notation_rule-inference.html")
        check("proofs/other.html", comment=True)
        for link, comment in (("#B", False), ("#B", True), ("proofs/other.html", False), ("proofs/notation_lost.html", False),
                              ("proofs/lost.html", True)):
            with self.subTest(link=link, comment=comment), self.assertRaisesRegex(AssertionError, "undeclared|leads to a missing page"):
                check(link, comment)

    def test_outlines_of_libraries_are_not_written_by_hand(self):
        for name in ("SelectorProofs/outline.html", "about.html"):
            page = self.directory / "site" / name
            page.parent.mkdir(parents=True, exist_ok=True)
            page.write_text("")
        with patch.object(checker, "WS", str(self.directory)):
            self.assertEqual(checker.site_files("site"), [str(self.directory / "site/about.html")])

    def test_program_path_on_a_page_exists(self):
        page = self.directory / "page.html"
        page.write_text("<!-- program/old.ML -->\n<code>program/mktd1/pedestal/typetheory.ML</code>, <code>program/mktd1/library/</code>\n"
                        "<code>program/types/typetheory.ML</code>\n")
        self.assertEqual(checker.missing_program_paths(str(page)), [(3, "program/types/typetheory.ML does not exist")])


if __name__ == '__main__':
    unittest.main()
