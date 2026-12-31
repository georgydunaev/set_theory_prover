#!/usr/bin/env python3
"""The PDF lane (tools/publish_pdfs_detached.sh) on small repositories, with stand-ins for the programs that build.

The remote refuses a push with a file over 100 MB, as GitHub does. Tested: such a file holds back no other, the status
names it and every file over 50 MB, and a commit that could not be pushed does not hinder the next run.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import unittest
import time_limit

ROOT = Path(__file__).resolve().parents[1]
SITE = "obeliskproofassistant.github.io"
REPOS = ("set_theory_prover", "foundations", SITE)
STAND_INS = {
    "tools/build_models.sh": "",
    "tools/build_tutorials.sh": """cd "$(dirname "$0")/.." && mkdir -p docs/explain/tutorials && cd docs/explain/tutorials
touch {mktd1,mktd2,mktd3,nbgt,base,obt,compiler}_tutorial.pdf
""",
    "tools/papers_index.py": "",
    "tools/math_entries.py": "",
    "tools/compiler_pages.py": "",
    "tools/proof_words.py": "",
    "tools/outline_standalone.py": "",
    "tools/library_outlines.py": "import sys\nif '--folders' in sys.argv:\n    print('Analysis')\n",
    # SYSTEM.size beside the outline of a system gives the megabytes of its PDF
    "tools/outline_pdfs.py": """import sys
from pathlib import Path
site = Path(sys.argv[1])
(site / "outlines").mkdir(exist_ok=True)
for file in site.glob("*/*.size"):
    with open(site / "outlines" / (file.stem + ".pdf"), "wb") as pdf:
        pdf.write(b"new")
        pdf.truncate(int(float(file.read_text()) * 1024 * 1024))
""",
}
HOOK = """#!/bin/sh
[ ! -e "$GIT_DIR/closed" ] || { echo closed >&2; exit 1; }
while read -r old new ref; do
  git rev-list --objects "$old..$new" | git cat-file --batch-check='%(objectsize) %(rest)' \\
    | awk '$1 > 104857600 { print "too large: " $2 > "/dev/stderr"; bad = 1 } END { exit bad }' || exit 1
done
"""


class PdfLane(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.base = Path(folder.name).resolve()
        self.ws = self.base / "ws"
        self.remote = self.base / f"{SITE}.git"
        self.env = {k: v for k, v in os.environ.items() if not k.startswith(("OBELISK_", "GIT_", "CLAUDE_CODE_REMOTE"))}
        self.env.update(PATH=f"{self.base / 'bin'}:{os.environ['PATH']}", GIT_CONFIG_GLOBAL="/dev/null", OBELISK_WS=str(self.ws))
        self.write(self.base / "bin/pdflatex", '#!/bin/sh\nfor a; do case "$a" in -output-directory=*) d="${a#*=}";; esac; done\n'
                   'echo book > "$d/001_foundations.pdf"; echo log > "$d/001_foundations.log"\n').chmod(0o755)
        self.write(self.base / "bin/biber", "#!/bin/sh\n").chmod(0o755)
        for name in REPOS:
            self.git(self.base, "init", "-q", "--bare", "-b", "main", f"{name}.git")
            self.git(self.base, "init", "-q", "-b", "main", str(self.ws / name))
            self.git(self.ws / name, "config", "user.name", "Test")
            self.git(self.ws / name, "config", "user.email", "test@example.invalid")
            self.git(self.ws / name, "remote", "add", "gitlab", str(self.base / f"{name}.git"))
        prover = self.ws / "set_theory_prover"
        for name, text in STAND_INS.items():
            self.write(prover / name, text)
        for name in ("publish_pdfs_detached.sh", "run_progress.py", "workspace_paths.py"):
            shutil.copy(ROOT / "tools" / name, prover / "tools")
        self.write(prover / ".gitignore", "__pycache__/\n")
        self.write(self.ws / "foundations/001_foundations.tex", "")
        for name in ("Small", "Large"):
            self.write(self.ws / SITE / f"outlines/{name}.pdf", "old")
        self.write(self.remote / "hooks/pre-receive", HOOK).chmod(0o755)

    @staticmethod
    def write(path, text):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def git(self, folder, *arguments):
        return subprocess.run(["git", "-C", str(folder), *arguments], env=self.env, text=True, capture_output=True, check=True,
                              timeout=time_limit.SECONDS).stdout.strip()

    def sizes(self, **sizes):
        """The next run makes PDFs of so many megabytes."""
        site = self.ws / SITE
        for name, size in sizes.items():
            self.write(site / f"{name}/{name}.size", str(size))
            self.write(site / f"{name}/{name}_outline.html", str(size))
        if self.git(self.remote, "for-each-ref"):
            self.git(site, "pull", "-q", "--rebase", "gitlab", "main", "--autostash")
        for name in REPOS:
            self.git(self.ws / name, "add", "-A")
            self.git(self.ws / name, "commit", "-qm", "sources", "--allow-empty")
            self.git(self.ws / name, "push", "-q", "gitlab", "main")

    def run_lane(self):
        """The last status of a run with the PDFs of the outlines."""
        runs = self.ws / "testing/runs"
        done = subprocess.run(["bash", str(self.ws / "set_theory_prover/tools/publish_pdfs_detached.sh"), "--outlines"], env=self.env,
                              text=True, capture_output=True, stdin=subprocess.DEVNULL, timeout=time_limit.SECONDS)
        self.assertIn("PDF lane started", done.stdout, done.stderr)
        run = Path((runs / "LATEST_PDF").read_text().strip())
        end = time.monotonic() + time_limit.SECONDS
        # history.log is written after the status, and the lock is free when the worker has ended
        while str(run) not in (runs / "history.log").read_text() if (runs / "history.log").exists() else True:
            self.assertLess(time.monotonic(), end, (run / "log.txt").read_text())
            time.sleep(0.1)
        subprocess.run(["flock", str(self.ws / "testing/pdf.lock"), "true"], check=True, timeout=time_limit.SECONDS)
        self.log = (run / "log.txt").read_text()
        status = (run / "status.txt").read_text()
        (runs / "history.log").unlink()
        shutil.rmtree(run)                      # the next one may begin in the same second
        return status

    def published(self, name):
        """(size, first bytes) of a PDF on the remote, or None."""
        found = subprocess.run(["git", "-C", str(self.remote), "show", f"main:outlines/{name}.pdf"], env=self.env,
                               capture_output=True, timeout=time_limit.SECONDS)
        return (len(found.stdout), found.stdout[:3]) if found.returncode == 0 else None

    def test_a_file_that_is_too_large_is_left_out(self):
        self.sizes(Small=0.5, Large=101, Fresh=101.5)
        status = self.run_lane()
        self.assertTrue(status.startswith("FAIL"), status + self.log)
        self.assertIn("outlines/Large.pdf(101MB", status)
        self.assertIn("outlines/Fresh.pdf(101MB", status)
        self.assertIn("the others are published", status)
        self.assertNotIn("Small", status)
        self.assertEqual(self.published("Small"), (512 * 1024, b"new"))
        self.assertEqual(self.published("Large"), (3, b"old"))
        self.assertIsNone(self.published("Fresh"))
        # nothing changed: the next run tries again, and fails again
        self.assertIn("outlines/Large.pdf(101MB", self.run_lane())
        # repaired
        self.sizes(Large=51.5, Fresh=1)
        status = self.run_lane()
        self.assertTrue(status.startswith("PASS"), status + self.log)
        self.assertTrue(status.rstrip().endswith("; over 50 MB: outlines/Large.pdf (51 MB)"), status)
        self.assertEqual(self.published("Large"), (51.5 * 1024 * 1024, b"new"))
        self.assertTrue(self.run_lane().startswith("SKIP"))

    def test_a_commit_that_was_not_pushed_does_not_block_the_next_run(self):
        self.sizes(Small=0.5)
        self.write(self.remote / "closed", "")
        status = self.run_lane()
        self.assertTrue(status.startswith("FAIL push PDFs"), status + self.log)
        clone = self.ws / "testing/pdf" / SITE
        stuck = self.git(clone, "rev-parse", "HEAD")
        self.assertEqual(self.git(clone, "rev-list", "--count", "gitlab/main..HEAD"), "1")
        (self.remote / "closed").unlink()
        status = self.run_lane()
        self.assertTrue(status.startswith("PASS"), status + self.log)
        self.assertEqual(self.published("Small"), (512 * 1024, b"new"))
        self.assertNotIn(stuck, self.git(clone, "rev-list", "HEAD").split())


if __name__ == "__main__":
    unittest.main()
