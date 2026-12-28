"""tools/cost_page.py: the tables count what the scripts recorded, and the public page has no amount of money."""
from datetime import datetime, timedelta, timezone
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("cost_page", ROOT / "tools/cost_page.py")
costs = importlib.util.module_from_spec(spec)
sys.modules["cost_page"] = costs
spec.loader.exec_module(costs)

NOW = datetime(2026, 12, 28, 12, tzinfo=timezone.utc)


class CostPage(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.site = Path(folder.name) / "site"
        self.site.mkdir()
        self.git("init", "-q")
        (self.site / "MKTD3").mkdir()
        (self.site / "MKTD3/page.html").write_text("x" * 2_000_000)
        self.git("add", "-A")
        for subject in ("Regenerate NBGT from set_theory_prover abc (a)", "Regenerate NBGT from set_theory_prover abd (b)",
                        "Tests: something"):
            self.git("commit", "-q", "--allow-empty", "-m", subject)
        runs = Path(folder.name) / "operations"
        runs.mkdir()
        line = "{}\tabc\t{}\t{}\t{}\t{}\n".format
        today, old = NOW.isoformat(), (NOW - timedelta(days=30)).isoformat()
        (runs / "1.tsv").write_text(line(today, "--full (scheduled full run)", "4m. exporter (#8189)", "120", "PASS")
                                    + line(today, "--changed", "4m. exporter (#8189)", "60", "FAIL")
                                    + line(today, "--changed", "5c. quick <step>", "1", "PASS")
                                    + line(today, "--changed", "4x. skipped", "0", "SKIP")
                                    + line(old, "fast", "4y. old", "900", "PASS"))
        patch = mock.patch.dict(os.environ, OBELISK_GATE_MEMORY=str(Path(folder.name) / "gate-memory"))
        patch.start()
        self.addCleanup(patch.stop)

    def git(self, *arguments):
        subprocess.run(["git", "-C", str(self.site), "-c", "user.name=T", "-c", "user.email=t@example.invalid",
                        "-c", "commit.gpgsign=false", *arguments], check=True)

    def test_page(self):
        since = datetime.now(timezone.utc) - timedelta(days=1)
        ran = costs.operations(NOW - timedelta(days=7))
        self.assertEqual(costs.slowest(ran)[0], ("4m. exporter", "3.0 min", "2", "1.5 min"))
        self.assertEqual(costs.repeated(ran, self.site, since), [("4m. exporter", "2"), ("publish the pages of NBGT", "2")])
        self.assertEqual(costs.full_runs(ran), [("2026-12-28", "scheduled full run")])
        self.assertIn(("site: MKTD3/", "2.0 MB"), costs.disk(self.site))
        page = costs.page(self.site, 7, NOW)
        self.assertIn("5c. quick &lt;step&gt;", page)
        self.assertNotIn("4y. old", page)
        self.assertNotIn("$", page)

    def test_shares_are_percentages(self):
        rows = [line.split("\t") for line in costs.SHARES.read_text(encoding="utf-8").splitlines() if not line.startswith("#")]
        for kind in ("tokens", "credits"):
            self.assertAlmostEqual(sum(float(percent) for k, _, percent in rows if k == kind), 100, delta=1)


if __name__ == "__main__":
    unittest.main()
