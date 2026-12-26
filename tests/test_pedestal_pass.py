"""Exercise gate provenance against real temporary Git working trees."""
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

HELPER = Path(__file__).resolve().parents[1] / "tools/pedestal_pass.py"
spec = importlib.util.spec_from_file_location("pedestal_pass", HELPER)
kp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(kp)


class PedestalPassTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name)
        self.git("init", "-q")
        self.git("config", "user.email", "test@example.invalid")
        self.git("config", "user.name", "Test")
        self.write(".gitignore", "build/\n__pycache__/\n")
        for directory in kp.SOURCE_DIRS:
            self.write(f"{directory}/source", directory)
        for filename in kp.SOURCE_FILES:
            self.write(filename, filename)
        self.write("docs/report", "documentation")
        self.commit()
        self.start = self.repo / "build/start.json"
        self.stamp = self.repo / "build/PEDESTAL_PASS.json"

    def git(self, *args):
        return kp.git(self.repo, *args)

    def write(self, path, value):
        target = self.repo / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(value)

    def commit(self):
        self.git("add", ".")
        self.git("commit", "-qm", "fixture")

    def pass_gate(self, mode="fast"):
        kp.begin(self.repo, self.start)
        kp.finish(self.repo, self.start, mode)

    def test_clean_pass_and_full_mode(self):
        for mode in ("fast", "full"):
            self.pass_gate(mode)
            self.assertEqual(kp.validate(self.repo)["mode"], mode)

    def test_every_source_path_invalidates_pass(self):
        paths = [f"{directory}/source" for directory in kp.SOURCE_DIRS] + list(kp.SOURCE_FILES)
        for path in paths:
            with self.subTest(path=path):
                self.pass_gate()
                self.write(path, "changed")
                with self.assertRaisesRegex(ValueError, "uncommitted"):
                    kp.validate(self.repo)
                self.git("checkout", "--", path)

    def test_uncommitted_run_is_recorded_but_not_exportable(self):
        self.write("examples/source", "changed")
        self.pass_gate()
        self.assertIs(kp.read_json(self.stamp)["uncommitted"], True)
        with self.assertRaisesRegex(ValueError, "uncommitted"):
            kp.validate(self.repo)

    def test_begin_invalidates_previous_success(self):
        self.pass_gate()
        kp.begin(self.repo, self.start)
        self.assertFalse(self.stamp.exists())

    def test_edits_during_verification_prevent_success(self):
        kp.begin(self.repo, self.start)
        self.write("program/source", "changed")
        with self.assertRaisesRegex(ValueError, "during verification"):
            kp.finish(self.repo, self.start, "fast")
        self.assertFalse(self.stamp.exists())

    def test_head_changes_during_verification_prevent_success(self):
        kp.begin(self.repo, self.start)
        self.write("docs/report", "changed")
        self.commit()
        with self.assertRaisesRegex(ValueError, "during verification"):
            kp.finish(self.repo, self.start, "fast")

    def generated_commit(self, value="changed"):
        self.write("docs/generated/report.txt", value)
        self.commit()

    def test_commit_of_generated_reports_keeps_the_pass(self):
        kp.begin(self.repo, self.start)
        self.generated_commit("during")
        kp.finish(self.repo, self.start, "fast")
        self.generated_commit("after")
        kp.validate(self.repo)

    def test_other_commits_beside_generated_reports_end_the_pass(self):
        cases = {"source below the reports": ["program/source", None], "source and report in one commit": ["tools/source"],
                 "document": ["docs/report"], "folder with a similar name": ["docs/generated_by_hand/x"],
                 "source changed and changed back": ["program/source", "back"]}
        for name, paths in cases.items():
            with self.subTest(name):
                kp.begin(self.repo, self.start)
                before = (self.repo / "program/source").read_text()
                self.write(paths[0], name)
                if len(paths) == 1:
                    self.write("docs/generated/report.txt", name)
                self.commit()
                if paths[-1] == "back":
                    self.write("program/source", before)
                    self.commit()
                self.generated_commit(name + " on top")
                with self.assertRaisesRegex(ValueError, "during verification"):
                    kp.finish(self.repo, self.start, "fast")
                self.assertFalse(self.stamp.exists())

    def test_uncommitted_source_beside_generated_commit_ends_the_pass(self):
        kp.begin(self.repo, self.start)
        self.generated_commit()
        self.write("program/source", "changed")
        with self.assertRaisesRegex(ValueError, "source_sha256"):
            kp.finish(self.repo, self.start, "fast")

    def test_moving_a_source_into_the_generated_folder_ends_the_pass(self):
        kp.begin(self.repo, self.start)
        (self.repo / "docs/generated").mkdir(parents=True)
        self.git("mv", "docs/report", "docs/generated/report")
        self.commit()
        with self.assertRaises(ValueError):
            kp.finish(self.repo, self.start, "fast")

    def test_reports_built_at_a_generated_commit(self):
        sources = kp.snapshot(self.repo)
        self.generated_commit()
        directory = self.repo / "build/site"
        for name in kp.REPORTS:
            self.write(f"build/site/{name}", "{}")
        build = self.git("rev-parse", "--short=7", "HEAD").decode().strip()
        kp.atomic_json(directory / "BUILD.json", {"commit": build})
        kp.atomic_json(self.start, sources)
        kp.record_reports(self.repo, self.start, directory)
        kp.check_reports(self.repo, directory, certified=False)
        self.write("program/source", "changed")
        self.commit()
        with self.assertRaises(ValueError):
            kp.check_reports(self.repo, directory, certified=False)

    def test_untracked_source_and_staged_source_invalidate_pass(self):
        self.pass_gate()
        self.write("program/new file\nwith newline.ML", "new")
        with self.assertRaises(ValueError):
            kp.validate(self.repo)
        self.git("add", "program")
        with self.assertRaises(ValueError):
            kp.validate(self.repo)

    def test_assume_unchanged_cannot_hide_content_changes(self):
        self.pass_gate()
        self.git("update-index", "--assume-unchanged", "program/source")
        self.write("program/source", "hidden change")
        self.assertFalse(kp.snapshot(self.repo)["uncommitted"])
        with self.assertRaisesRegex(ValueError, "source contents"):
            kp.validate(self.repo)

    def test_deleted_source_invalidates_pass(self):
        self.pass_gate()
        (self.repo / "program/source").unlink()
        with self.assertRaises(ValueError):
            kp.validate(self.repo)

    def test_unrelated_document_edit_does_not_invalidate(self):
        self.pass_gate()
        self.write("docs/report", "changed")
        self.write("docs/pending", "independent work")
        kp.validate(self.repo)

    def test_symlink_sources_rejected(self):
        (self.repo / "program/source").unlink()
        (self.repo / "program/source").symlink_to(self.repo / "docs/report")
        with self.assertRaisesRegex(ValueError, "symlink"):
            kp.begin(self.repo, self.start)

    def test_legacy_and_malformed_stamps_rejected(self):
        for value in ('{"commit": "abc", "uncommitted": false}', '[]', '{bad json'):
            self.write("build/PEDESTAL_PASS.json", value)
            with self.assertRaises(ValueError):
                kp.validate(self.repo)

    def test_missing_stamp_rejected(self):
        with self.assertRaises(FileNotFoundError):
            kp.validate(self.repo)

    def test_changed_head_invalidates_success(self):
        self.pass_gate()
        self.write("docs/report", "changed")
        self.commit()
        with self.assertRaisesRegex(ValueError, "HEAD"):
            kp.validate(self.repo)

    def test_publish_validates_before_writing(self):
        self.pass_gate()
        destination = self.repo / "output/pass.json"
        command = ["python3", str(HELPER), "--repo", str(self.repo),
                   "publish", str(destination)]
        result = subprocess.run(command, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(destination.read_text()), kp.validate(self.repo))
        destination.unlink()
        self.write("tools/source", "changed")
        result = subprocess.run(command, capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(destination.exists())


if __name__ == "__main__":
    unittest.main()
