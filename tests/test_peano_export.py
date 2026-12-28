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
        cls.report = json.loads((cls.output / "certificates/recursion_theorem_zf.cert.json").read_text())

    def test_report_contains_checked_statements_and_programs(self):
        records = self.report["theorems"]
        self.assertEqual(len(records), 11)
        self.assertEqual(self.report["verified_peano_theorems_count"], len(records))
        self.assertEqual(len({record["name"] for record in records}), len(records))
        self.assertIn("All 11 Dedekind-Peano", self.export.stdout)
        for record in records:
            self.assertTrue(record["statement"])
            self.assertTrue(record["proof_program"])
        self.assertEqual(next(r for r in records if r["name"] == "add_zero")["axioms_used"], [])

    def test_dependencies_are_actual_helper_assumptions(self):
        declared = {item["name"]: item["type"] for item in self.report["assumed_signature"]}
        used = set().union(*(set(item["axioms_used"]) for item in self.report["theorems"]))
        self.assertEqual(set(self.report["axioms_used"]), used)
        self.assertTrue(used <= declared.keys())
        self.assertIn("pst_nat_congruence_succ_right", used)
        self.assertNotIn("pst_replacement_schema", used)
        self.assertTrue(declared["pst_nat_congruence_succ_right"].startswith("(Pi (m : Nat)"))

    def test_no_fabricated_seal_or_general_zf_claim(self):
        self.assertEqual(self.report["certificate_kind"], "pedestal_check_report")
        self.assertFalse(self.report["general_zf_recursion_theorem_verified"])
        for field in ("sha256_seal", "steps_hash", "inference_steps_count", "conclusion"):
            self.assertNotIn(field, self.report)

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
