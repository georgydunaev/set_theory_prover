"""The downloadable arithmetic report must describe real checked proof terms."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest
import time_limit

ROOT = Path(__file__).resolve().parents[1]


@unittest.skipUnless(shutil.which("poly"), "Poly/ML is required")
class PeanoExportTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.tmp.cleanup)
        cls.output = Path(cls.tmp.name)
        env = dict(os.environ, OBELISK_GEN_DIR=str(cls.output))
        cls.export = subprocess.run(
            ["poly", "-q", "--error-exit", "--maxheap", "2000", "--use", "site/export_certificates_and_bundles.ML"],
            cwd=ROOT / "program", env=env, stdin=subprocess.DEVNULL,
            capture_output=True, text=True, timeout=time_limit.SECONDS)
        if cls.export.returncode:
            raise AssertionError(cls.export.stdout + cls.export.stderr)
        cls.report = json.loads((cls.output / "certificates/mktd3_arithmetic.json").read_text())

    def test_report_contains_checked_statements_and_programs(self):
        records = self.report["theorems"]
        self.assertEqual(len(records), 11)
        self.assertEqual(self.report["theorem_count"], len(records))
        self.assertEqual(len({record["name"] for record in records}), len(records))
        self.assertIn("checked 11 theorems of arithmetic", self.export.stdout)
        for record in records:
            self.assertTrue(record["statement"])
            self.assertTrue(record["proof_program"])

    def test_the_proofs_use_no_assumptions(self):
        """GitHub #147: the context declares only the proposition False."""
        self.assertEqual([entry["name"] for entry in self.report["context"]], ["False"])

    def test_readme_lists_every_published_file(self):
        """GitHub #140. A file of a system is listed by its ending: SYSTEM_library.json."""
        readme = (self.output / "README.md").read_text()
        rows = "|".join(re.escape(name).replace("SYSTEM", r"\w+")
                        for line in readme.splitlines() if line.startswith("| `") for name in re.findall(r"`([^` ]+)`", line.split(" | ")[0]))
        site = ROOT.parent / "obeliskproofassistant.github.io/generated"
        published = [f.relative_to(folder).as_posix() for folder in (site, self.output) for f in folder.rglob("*") if f.is_file()]
        self.assertEqual([f for f in published if f != "README.md" and not re.fullmatch(rows, f)], [])

    def test_downloadable_bundle_compiles_and_checks(self):
        """In a folder with nothing else, and without the files of this repository (#8438)."""
        bundle = (self.output / "export/obelisk_unfolded.ML").read_text()
        self.assertNotIn('mktd3Path "', bundle)   # the only way to the files of the repository
        empty = self.output / "empty"
        empty.mkdir()
        result = subprocess.run(
            ["poly", "-q", "--error-exit", "--maxheap", "2000", "--use", str(self.output / "export/obelisk_unfolded.ML")],
            cwd=empty, stdin=subprocess.DEVNULL,
            capture_output=True, text=True, timeout=time_limit.SECONDS)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("[ObeliskMonolithicMain] Verified", result.stdout)


if __name__ == "__main__":
    unittest.main()
