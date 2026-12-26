"""tools/step_memory.py: a step is current only while every file of its last PASS is as it was."""
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("step_memory", ROOT / "tools/step_memory.py")
memory = importlib.util.module_from_spec(spec)
spec.loader.exec_module(memory)


class StepMemory(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.repo = Path(folder.name).resolve()
        for name in ("read.ML", "other.ML", "lib/a.ML", "tools/verify_pedestals.sh"):
            (self.repo / name).parent.mkdir(exist_ok=True)
            (self.repo / name).write_text(name)
        (self.repo / ".gitignore").write_text("build/\n")
        subprocess.run(["git", "init", "-q", str(self.repo)], check=True)
        self.reads = self.repo / "build.reads"
        self.reads.write_text(f"{self.repo}/read.ML\n/elsewhere/x.ML\nSYSTEM ls\n")
        patch = mock.patch.object(memory, "REPO", self.repo)
        patch.start()
        self.addCleanup(patch.stop)

    def run_tool(self, *arguments):
        with mock.patch.object(sys, "argv", ["step_memory.py", *arguments]), mock.patch.object(sys, "stderr"):
            return memory.main()

    def test_a_step_is_current_until_one_of_its_files_changes(self):
        self.assertEqual(self.run_tool("current", "s"), 1)
        self.assertEqual(self.run_tool("record", "s", str(self.reads)), 0)
        self.assertEqual(self.run_tool("current", "s"), 0)
        (self.repo / "other.ML").write_text("changed")
        self.assertEqual(self.run_tool("current", "s"), 0)
        for name in ("read.ML", "tools/verify_pedestals.sh"):
            before = (self.repo / name).read_text()
            (self.repo / name).write_text("changed")
            self.assertEqual(self.run_tool("current", "s"), 1, name)
            (self.repo / name).write_text(before)
            self.assertEqual(self.run_tool("current", "s"), 0, name)

    def test_a_new_or_deleted_file_of_a_path_counts(self):
        self.run_tool("record", "s", str(self.reads), "lib")
        (self.repo / "lib/b.ML").write_text("new")
        self.assertEqual(self.run_tool("current", "s"), 1)
        (self.repo / "lib/b.ML").unlink()
        self.assertEqual(self.run_tool("current", "s"), 0)
        (self.repo / "lib/a.ML").unlink()
        self.assertEqual(self.run_tool("current", "s"), 1)

    def test_a_forgotten_step_and_one_without_files_run(self):
        self.run_tool("record", "s", str(self.reads))
        self.run_tool("forget", "s")
        self.assertEqual(self.run_tool("current", "s"), 1)
        self.reads.write_text("")
        self.assertEqual(self.run_tool("record", "s", str(self.reads)), 1)
        self.assertEqual(self.run_tool("current", "s"), 1)


if __name__ == "__main__":
    unittest.main()
