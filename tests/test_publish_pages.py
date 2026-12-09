"""tools/publish_pages.py on small stages: short names, ownership, and failure with a retained stage."""
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import unittest

TOOL = Path(__file__).resolve().parents[1] / "tools/publish_pages.py"


class PublishPagesTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        self.site = self.base / "site"
        self.root = self.site / "generated"
        self.root.mkdir(parents=True)

    def stage(self, files):
        stage = Path(tempfile.mkdtemp(dir=self.base))
        for name, text in files.items():
            (stage / name).parent.mkdir(parents=True, exist_ok=True)
            (stage / name).write_text(text)
        return stage

    def publish(self, owner, stage):
        return subprocess.run([sys.executable, str(TOOL), owner, str(stage), str(self.root)],
                              capture_output=True, text=True, timeout=60)

    def test_top_page_is_stored_under_its_full_name_with_a_short_symlink(self):
        stage = self.stage({"MKTD2_outline.html": '<body><a href="MKTD2_index.html">i</a></body>',
                            "MKTD2_index.html": "<body>index</body>",
                            "MKTD2_library.json": "{}",
                            "mktd2_record_thm_a01.html": '<body><a href="MKTD2_outline.html">o</a></body>'})
        result = self.publish("MKTD2", stage)
        self.assertEqual(result.returncode, 0, result.stderr)
        tree = self.site / "MKTD2"
        self.assertTrue((tree / "MKTD2_outline.html").is_file())
        self.assertTrue((tree / "outline.html").is_symlink())
        self.assertEqual(os.readlink(tree / "outline.html"), "MKTD2_outline.html")
        self.assertIn('href="index.html"', (tree / "outline.html").read_text())
        self.assertIn('href="../outline.html"', (tree / "theorems/thm_a01.html").read_text())
        self.assertTrue((self.root / "MKTD2_library.json").is_file())
        self.assertFalse(stage.exists())

    def test_failure_keeps_the_stage_and_names_a_retry_command(self):
        stage = self.stage({"MKTD3_index.html": "<body>index</body>"})
        self.site.chmod(stat.S_IRUSR | stat.S_IXUSR)  # no space to prepare the pages
        self.addCleanup(self.site.chmod, stat.S_IRWXU)
        result = self.publish("MKTD3", stage)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("retained stage: " + str(stage), result.stderr)
        self.assertIn("retry: python3", result.stderr)
        self.assertTrue((stage / "MKTD3_index.html").is_file())
        self.assertFalse((self.site / "MKTD3").exists())
        self.site.chmod(stat.S_IRWXU)
        retry = self.publish("MKTD3", stage)
        self.assertEqual(retry.returncode, 0, retry.stderr)
        self.assertTrue((self.site / "MKTD3/index.html").is_symlink())


if __name__ == "__main__":
    unittest.main()
