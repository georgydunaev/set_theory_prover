"""tools/step_memory.py: a step is skipped only while all that it read at its last PASS is as it was."""
import importlib.util
import os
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

GATE = 'step "1. one" &&\nif true; then ok; fi\nstep "2. two" &&\nif true; then ok; fi\n'


class StepMemory(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.repo = Path(folder.name).resolve() / "repo"
        self.tmp = Path(folder.name).resolve() / "tmp"
        self.tmp.mkdir()
        for name in ("read.ML", "other.ML", "lib/a.ML", "written.txt"):
            self.put(name, name)
        self.put("tools/verify_pedestals.sh", GATE)
        self.put(".gitignore", "build/\n")
        self.put("build/log", "")
        subprocess.run(["git", "init", "-q", str(self.repo)], check=True)
        self.put("../beside/page.html", "page")
        subprocess.run(["git", "init", "-q", str(self.repo.parent / "beside")], check=True)
        for patch in (mock.patch.object(memory, "REPO", self.repo), mock.patch.object(memory, "versions", lambda: ["5"]),
                      mock.patch.dict(os.environ, {"OBELISK_GATE_MEMORY": str(self.repo.parent / "shared/gate")})):
            patch.start()
            self.addCleanup(patch.stop)

    def put(self, name, text):
        path = self.repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def opened(self, name, flags="O_RDONLY"):
        return f'openat(AT_FDCWD</x>, "{name}", {flags}) = 3<{os.path.normpath(self.repo / name)}>'

    def run_gate(self, *trace):
        """A run with this trace; the root process is 10."""
        memory.plan(self.tmp)
        (self.tmp / "progress.log").write_text("1. one\n1. one\t7\tPASS\n")
        (self.tmp / "trace").write_text("\n".join(trace) + "\n")
        with mock.patch.object(sys, "argv", ["step_memory.py", "record", str(self.tmp), "--changed"]):
            memory.main()

    def step_one(self, *middle):
        self.run_gate('10 openat(AT_FDCWD</x>, "/obelisk-gate-mark/begin/1", O_RDONLY) = -1 ENOENT (No such file or directory)',
                      *middle, '10 openat(AT_FDCWD</x>, "/obelisk-gate-mark/pass/1", O_RDONLY) = -1 ENOENT (No such file or directory)')

    def skipped(self):
        memory.plan(self.tmp)
        return (self.tmp / "unchanged").read_text().split()

    def changes(self, name, text="changed"):
        """Is step 1 repeated when this file changes, and skipped again when it is as before?"""
        before = (self.repo / name).read_text() if (self.repo / name).exists() else None
        self.put(name, text)
        repeated = self.skipped() == []
        self.put(name, before) if before is not None else (self.repo / name).unlink()
        self.assertEqual(self.skipped(), ["1"])
        return repeated

    def test_a_step_is_skipped_until_a_file_that_it_read_changes(self):
        self.assertEqual(self.skipped(), [])
        # a child whose first line comes before the end of its parent's clone; a call in two parts
        self.step_one("10 clone(child_stack=NULL, flags=CLONE_CHILD_SETTID|SIGCHLD <unfinished ...>",
                      "11 " + self.opened("read.ML"),
                      "10 <... clone resumed>, child_tidptr=0x7f) = 11",
                      f'11 openat(AT_FDCWD</x>, "page", O_RDONLY <unfinished ...>',
                      f'11 <... openat resumed>) = 3<{self.repo.parent}/beside/page.html>',
                      "11 " + self.opened("written.txt", "O_WRONLY|O_CREAT"),
                      "11 " + self.opened("build/log"),
                      "11 +++ exited with 0 +++")
        self.assertEqual(self.skipped(), ["1"])
        self.assertTrue(self.changes("read.ML"))
        self.assertTrue(self.changes("../beside/page.html"))
        self.assertTrue(self.changes("tools/verify_pedestals.sh", GATE.replace("one", "uno")))
        for name in ("other.ML", "written.txt", "build/log", "new.ML"):
            self.assertFalse(self.changes(name), name)

    def test_what_the_gate_reads_after_a_step_is_not_the_steps(self):
        self.run_gate(*('10 openat(AT_FDCWD</x>, "/obelisk-gate-mark/%s/1", O_RDONLY) = -1 ENOENT (x)' % verb if verb != "read"
                        else "10 " + self.opened("read.ML") for verb in ("begin", "read", "pass")),
                      "10 " + self.opened("other.ML"))
        self.assertFalse(self.changes("other.ML"))

    def test_a_new_name_in_a_listed_folder_counts(self):
        self.step_one("10 " + self.opened("read.ML"), "10 " + self.opened("lib", "O_RDONLY|O_DIRECTORY"))
        self.assertTrue(self.changes("lib/b.ML"))
        self.assertFalse(self.changes("lib/a.ML"))

    def test_a_step_that_failed_or_read_nothing_is_not_remembered(self):
        self.run_gate('10 openat(AT_FDCWD</x>, "/obelisk-gate-mark/begin/1", O_RDONLY) = -1 ENOENT (x)', "10 " + self.opened("read.ML"))
        self.assertEqual(self.skipped(), [])
        self.step_one()
        self.assertEqual(self.skipped(), [])

    def test_a_file_edited_during_the_run_is_not_remembered(self):
        with mock.patch.object(memory, "operations", lambda *_: self.put("read.ML", "edited")):
            self.step_one("10 " + self.opened("read.ML"))
        self.assertEqual(self.skipped(), [])

    def test_two_branches_are_both_remembered(self):
        self.step_one("10 " + self.opened("read.ML"))
        self.put("read.ML", "branch")
        self.step_one("10 " + self.opened("read.ML"))
        self.assertFalse(self.changes("read.ML", "read.ML"))

    def test_a_compiled_python_module_stands_for_its_source(self):
        self.put("lib/helper.py", "")
        self.put("lib/__pycache__/helper.cpython-313.pyc", "")
        self.step_one("10 " + self.opened("read.ML"), "10 " + self.opened("lib/__pycache__/helper.cpython-313.pyc"))
        self.assertTrue(self.changes("lib/helper.py"))

    def test_a_trace_without_marks_is_one_step(self):
        (self.tmp / "trace").write_text("\n".join([
            "10 " + self.opened("read.ML"), "10 vfork() = 11", "11 " + self.opened("other.ML"),
            "11 " + self.opened("written.txt", "O_WRONLY|O_CREAT")]) + "\n")
        opened = memory.reads(self.tmp / "trace", "page")[0]["page"]
        self.assertEqual(set(memory.used(opened, memory.Tree())[0]), {"read.ML", "other.ML"})

    def test_a_run_leaves_its_times(self):
        self.step_one()
        file, = (self.repo.parent / "shared/operations").glob("*.tsv")
        self.assertEqual(file.read_text().rstrip("\n").split("\t")[2:], ["--changed", "1. one", "7", "PASS"])


class Gate(unittest.TestCase):
    def test_a_full_run_without_a_reason_is_refused(self):
        environment = {k: v for k, v in os.environ.items() if k != "OBELISK_FULL_RUN"}
        for arguments in (["--full"], ["--full", "--because", ""], ["--full", "--because"], ["--changed", "x"]):
            run = subprocess.run(["bash", str(ROOT / "tools/verify_pedestals.sh"), *arguments], env=environment,
                                 capture_output=True, text=True, timeout=100)
            self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
            self.assertEqual(run.stdout, "")


if __name__ == "__main__":
    unittest.main()
