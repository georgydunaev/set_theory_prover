"""The lookup must keep a historical export separate from current prover evidence."""
import json
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


TOOL = Path(__file__).resolve().parents[1] / "tools/theorem_lookup.py"


class LookupProvenanceTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        prover = root / "prover"
        self.tool = prover / "tools/theorem_lookup.py"
        self.tool.parent.mkdir(parents=True)
        shutil.copyfile(TOOL, self.tool)
        shutil.copyfile(TOOL.with_name("workspace_paths.py"), self.tool.with_name("workspace_paths.py"))
        (prover / "SOURCE_REVISION").write_text("1111111\n")
        docs = prover / "docs" / "generated"
        docs.mkdir(parents=True)
        (docs / "EVIDENCE_REGISTER.txt").write_text("MKTD1A pedestal rules\nInT  [extension]\n  Tests: z\n")
        (docs / "PROGRAM_FILES.md").write_text("")
        self.exports = root / "archive/generated"
        self.exports.mkdir(parents=True)
        (self.exports.parent / "SITE_REVISION").write_text("2222222\n")
        (self.exports / "BUILD.json").write_text('{"commit":"3333333"}')
        (self.exports / "theory_db.json").write_text('{"entries":[]}')
        (self.exports / "MKTD3_library.json").write_text('{"records":[{"name":"InT","num":"9.1"}]}')

    def lookup(self, *args):
        output = subprocess.check_output([sys.executable, self.tool, "--exports", self.exports, *args])
        return json.loads(output)

    def test_mixed_results(self):
        exported, register = self.lookup("InT")
        self.assertEqual(exported["site_checkout"]["revision"], "2222222")
        self.assertEqual(exported["export_build_commit"], "3333333")
        self.assertIsNone(exported["fingerprint_sources"])
        self.assertEqual(register["register_checkout"]["revision"], "1111111")
        self.assertNotIn("export_build_commit", register)

    def test_unknown_revision_and_no_match(self):
        (self.exports.parent / "SITE_REVISION").unlink()
        result = self.lookup("--provenance", "absent")
        self.assertIsNone(result["selected_exports"]["site_checkout"]["revision"])
        self.assertEqual(result["local_prover_checkout"]["revision_source"], "SOURCE_REVISION")
        self.assertEqual(result["matches"], [])
        self.assertEqual(result, self.lookup("--provenance"))

    def test_partial_or_stale_fingerprint_rejected_for_provenance(self):
        names = ["theory_db.json", "MKTD3_library.json"]
        digests = {name: hashlib.sha256((self.exports / name).read_bytes()).hexdigest() for name in names}
        fingerprint = self.exports / "REPORT_FINGERPRINT.json"
        fingerprint.write_text(json.dumps({"sha256": digests}))
        self.assertEqual(self.lookup("--provenance")["matches"], [])
        for invalid in [{}, {names[0]: digests[names[0]]}, {**digests, names[1]: "0" * 64}]:
            with self.subTest(digests=invalid):
                fingerprint.write_text(json.dumps({"sha256": invalid}))
                result = subprocess.run([sys.executable, self.tool, "--exports", self.exports, "--provenance"],
                                        text=True, capture_output=True)
                self.assertEqual(result.returncode, 1)
                self.assertIn("differs from its report fingerprint", result.stderr)
