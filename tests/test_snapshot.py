"""tools/snapshot.py on a small repository made here: contents, links, what is left out."""
from datetime import datetime, timezone
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import snapshot


class TestSnapshot(unittest.TestCase):
    def test_small_repository(self):
        with tempfile.TemporaryDirectory() as work:
            source = Path(work) / "source"
            (source / "pages").mkdir(parents=True)
            (source / "memories").mkdir()
            (source / "pages/long_name.html").write_text("page")
            (source / "memories/note.md").write_text("note")
            (source / "run.sh").write_text("echo")
            (source / "run.sh").chmod(0o755)
            os.symlink("long_name.html", source / "pages/a.html")
            os.symlink("pages/a.html", source / "b.html")
            git = ["git", "-C", str(source), "-c", "user.name=t", "-c", "user.email=t@example.invalid",
                   "-c", "commit.gpgsign=false"]
            for command in (["init", "-q", "-b", "main"], ["add", "."], ["commit", "-q", "-m", "x"]):
                subprocess.run(git + command, check=True)
            (source / "uncommitted.txt").write_text("private")
            target = Path(work) / "x.zip"
            snapshot.write_snapshot(target, [("set_theory_prover", source.as_uri(), "a test")],
                                    datetime(2027, 1, 2, tzinfo=timezone.utc))
            top = "obelisk-2027-01-02/"
            with zipfile.ZipFile(target) as archive:
                self.assertEqual(sorted(archive.namelist()), sorted(
                    [top + "README.txt"] + [top + "set_theory_prover/" + name
                                            for name in ("run.sh", "b.html", "pages/a.html", "pages/long_name.html")]))
                self.assertEqual(archive.read(top + "set_theory_prover/b.html"), b"page")
                self.assertTrue(archive.getinfo(top + "set_theory_prover/run.sh").external_attr >> 16 & 0o100)
                commit = subprocess.run(git + ["rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout
                self.assertIn(commit.strip(), archive.read(top + "README.txt").decode())


if __name__ == "__main__":
    unittest.main()
