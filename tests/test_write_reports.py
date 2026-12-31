"""tools/write_reports.py pushes its reports although somebody else has pushed the same ones meanwhile."""
import os
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
import write_reports  # noqa: E402


def git(folder, *args):
    return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.org", "-C", folder, *args], check=True,
                          capture_output=True, text=True).stdout


class Push(unittest.TestCase):
    def test_a_report_that_was_pushed_meanwhile_is_replaced(self):
        with tempfile.TemporaryDirectory() as folder:
            remote, ours, other = (os.path.join(folder, n) for n in ("remote", "ours", "other"))
            git(folder, "init", "-q", "--bare", "-b", "main", remote)
            git(folder, "clone", "-q", "-o", "gitlab", remote, other)

            def write(clone, text):
                with open(os.path.join(clone, "report.txt"), "w", encoding="utf-8") as f:
                    f.write(text)
                git(clone, "add", "report.txt")
            write(other, "old\n")
            git(other, "commit", "-q", "-m", "old")
            git(other, "push", "-q", "gitlab", "HEAD:main")
            git(folder, "clone", "-q", "-o", "gitlab", remote, ours)
            for name, value in (("user.name", "t"), ("user.email", "t@example.org")):
                git(ours, "config", name, value)
            write(other, "of somebody else\n")
            git(other, "commit", "-q", "-m", "meanwhile")
            git(other, "push", "-q", "gitlab", "HEAD:main")
            write(ours, "ours\n")
            self.assertTrue(write_reports.push(ours, "abc").startswith("pushed"))
            self.assertEqual(git(remote, "show", "main:report.txt"), "ours\n")
            self.assertEqual(git(remote, "rev-list", "--count", "main").strip(), "3")


if __name__ == "__main__":
    unittest.main()
