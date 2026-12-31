"""The detached site run (tools/regen_site_detached.sh) on small repositories, with stand-ins for its programs.

Only the publishing and the choice of the folder are tested: what a run commits, pushes and leaves alone in its clones.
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
# the programs that a run calls and that this test does not need
STAND_INS = {
    "tools/verify_pedestals.sh": "echo '1. a step  1s PASS'\n",
    "tools/publish_pdfs_detached.sh": "echo 'PDF lane started'\n",
    "tools/publish_pages.py": "print('glossary/mktd1.html')\n",
    "tools/pedestal_pass.py": "raise SystemExit(1)\n",
    "tools/check_references.py": "",
    "tools/check_statement_sizes.py": "",
    "tools/book_pictures.py": "",
    "tools/write_reports.py": "",
    "tools/cost_page.py": "",
    "tests/test_generated_latex_identifiers.py": "import unittest\nclass T(unittest.TestCase):\n    def test(self):\n        pass\n",
}
# A PDF lane that publishes library/index.html some seconds after its second start, the one after the pages of the systems; {end} are its last commands.
LANE = """[ "${{1:-}}" = --outlines ] || {{ echo 'PDF lane started'; exit 0; }}
run="${{OBELISK_WS}}/testing/runs/20270101-000000-pdf"
mkdir -p "$run"; echo 'QUEUED pdf' > "$run/status.txt"
cat > "$run/worker.sh" <<'END'
cd "$2" && echo 'RUNNING build' > status.txt && sleep 3
git clone -q "$(git -C "${{OBELISK_WS}}/%s" remote get-url gitlab)" site && cd site
echo whole > library/index.html
git -c user.name=T -c user.email=t@example.invalid commit -qam lane && git push -q origin HEAD:main
{end}
END
setsid nohup bash "$run/worker.sh" --worker "$run" "" > "$run/log.txt" 2>&1 < /dev/null &
echo 'PDF lane started'
""" % SITE
# A link checker for which library/index.html is broken until the lane has written it.
CHECKER = """from pathlib import Path
site = Path(__file__).resolve().parents[1]
found = [(site / name).read_text().strip() for name in ("library/index.html", "A/index.html")]
print("checked:", *found)
raise SystemExit(found[0] != "whole")
"""


SITE_TEST = """import unittest


class Pages(unittest.TestCase):
    def test_page(self):
        self.assertTrue({})
"""


class SiteRunTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.base = Path(folder.name).resolve()
        self.ws = self.base / "ws"
        self.testing = self.ws / "testing"
        self.clone = self.testing / SITE
        (self.base / "bin").mkdir()
        (self.base / "bin/poly").write_text("#!/bin/sh\nexit 0\n")
        (self.base / "bin/poly").chmod(0o755)
        self.env = {k: v for k, v in os.environ.items() if not k.startswith(("OBELISK_", "GIT_", "CLAUDE_CODE_REMOTE"))}
        self.env.update(PATH=f"{self.base / 'bin'}:{os.environ['PATH']}", GIT_CONFIG_GLOBAL="/dev/null", OBELISK_WS=str(self.ws))
        for name in REPOS:
            self.git(self.base, "init", "-q", "--bare", "-b", "main", f"{name}.git")
            self.git(self.base, "init", "-q", "-b", "main", str(self.ws / name))
            self.configure(self.ws / name)
            self.git(self.ws / name, "remote", "add", "gitlab", str(self.base / f"{name}.git"))
        prover = self.ws / "set_theory_prover"
        for name, text in STAND_INS.items():
            self.write(prover / name, text)
        for name in ("regen_site_detached.sh", "run_progress.py", "workspace_paths.py"):
            shutil.copy(ROOT / "tools" / name, prover / "tools")
        self.write(prover / "program/README.md", "")
        self.write(prover / "docs/generated/report.txt", "old\n")
        self.write(prover / ".gitignore", "__pycache__/\n")
        self.write(self.ws / "foundations/generated/latex/a.tex", "old\n")
        for name in ("generated/data.json", "A/index.html", "A/gone.html", "B/index.html", "MKTD3/symbols/s.html", "MKTD3/index.html",
                     "glossary/mktd1.html", "papers/paper.pdf"):
            self.write(self.ws / SITE / name, "old\n")
        self.write(self.ws / SITE / "tools/check_html_links.py", "")
        self.write(self.ws / SITE / "tests/test_pages.py", SITE_TEST.format("True"))

    @staticmethod
    def write(path, text):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def git(self, folder, *arguments):
        return subprocess.run(["git", "-C", str(folder), *arguments], env=self.env, text=True, capture_output=True, check=True,
                              timeout=time_limit.SECONDS).stdout.strip()

    def configure(self, folder):
        self.git(folder, "config", "user.name", "Test")
        self.git(folder, "config", "user.email", "test@example.invalid")

    def published(self, name, repo=SITE):
        return self.git(self.base / f"{repo}.git", "show", f"main:{name}")

    def subjects(self):
        return self.git(self.base / f"{SITE}.git", "log", "--reverse", "--format=%s", "main").splitlines()

    def script(self, *arguments, folder=None, **env):
        return subprocess.run(["bash", str((folder or self.ws) / "set_theory_prover/tools/regen_site_detached.sh"), *arguments],
                              env={**self.env, **env}, text=True, capture_output=True, stdin=subprocess.DEVNULL,
                              timeout=time_limit.SECONDS)

    def run_with(self, export):
        """A full run whose export is the bash script `export`, which has the commands `publish SYSTEM`, as
        tools/export_site.sh calls it, and `elsewhere FILE`, a push of FILE by somebody else. Returns its last status and log."""
        self.write(self.ws / "set_theory_prover/tools/export_site.sh", f"""
set -euo pipefail
site="{self.clone}"
publish() {{ ${{OBELISK_ON_PUBLISHED}} "$1" || echo "UNPUBLISHED $1"; }}
elsewhere() {{
  echo elsewhere > "{self.base}/other/$1"
  git -C "{self.base}/other" add -A
  git -C "{self.base}/other" commit -qm "elsewhere $1"
  git -C "{self.base}/other" pull -q --rebase origin main
  git -C "{self.base}/other" push -q origin HEAD:main
}}
{export}""")
        for name in REPOS:
            self.git(self.ws / name, "add", "-A")
            self.git(self.ws / name, "commit", "-qm", "start")
            self.git(self.ws / name, "push", "-q", "gitlab", "main")
        self.git(self.base, "clone", "-q", str(self.base / f"{SITE}.git"), "other")
        self.configure(self.base / "other")
        started = self.script("--full")
        self.assertIn("started pid", started.stdout, started.stderr)
        run = Path((self.testing / "runs/LATEST").read_text().strip())
        end = time.monotonic() + time_limit.SECONDS
        while (run / "status.txt").read_text().startswith(("QUEUED", "WAITING", "RUNNING")) or not (run / "status.txt").read_text():
            self.assertLess(time.monotonic(), end, (run / "log.txt").read_text())
            time.sleep(0.2)
        waited = self.script("--wait")     # also until the worker has written its last files
        self.assertIn(str(run), waited.stdout)
        return (run / "status.txt").read_text(), (run / "log.txt").read_text()

    def test_a_push_from_elsewhere_while_other_systems_are_written(self):
        """The first system goes out although main has moved, and nothing that another program has in the clone, written,
        deleted or staged, is changed or published."""
        status, log = self.run_with("""
echo new > "$site/A/index.html"; rm "$site/A/gone.html"; echo new > "$site/generated/data.json"; echo new > "$site/MKTD3/symbols/s.html"
echo half > "$site/B/index.html"; echo half > "$site/MKTD3/index.html"; echo half > "$site/B/new.html"
git -C "$site" add B/index.html
elsewhere papers/paper.pdf
publish A
git -C "$site" status --porcelain > "$site/../after_A"
git --git-dir="$site/../../../%s.git" log --format=%%s main > "$site/../main_after_A"
git --git-dir="$site/../../../%s.git" show main:B/index.html main:MKTD3/index.html > "$site/../B_after_A"
elsewhere papers/other.pdf
echo new > "$site/B/index.html"; rm "$site/B/new.html"
publish B
""" % (SITE, SITE))
        self.assertNotIn("UNPUBLISHED", log)
        self.assertEqual((self.testing / "after_A").read_text(), "M  B/index.html\n M MKTD3/index.html\n?? B/new.html\n")
        self.assertIn("Regenerate A", (self.testing / "main_after_A").read_text())
        self.assertEqual((self.testing / "B_after_A").read_text(), "old\nold\n")
        for name, text in (("A/index.html", "new"), ("B/index.html", "new"), ("generated/data.json", "new"), ("MKTD3/symbols/s.html", "new"),
                           ("papers/paper.pdf", "elsewhere"), ("papers/other.pdf", "elsewhere")):
            self.assertEqual(self.published(name), text, name)
        with self.assertRaises(subprocess.CalledProcessError):
            self.published("A/gone.html")
        self.assertEqual([s.split(" from")[0] for s in self.subjects()],
                         ["start", "elsewhere papers/paper.pdf", "Regenerate A", "elsewhere papers/other.pdf", "Regenerate B", "Regenerate site"])
        self.assertTrue(status.startswith("PASS"), status + log)
        self.assertEqual(status.count(SITE + "@"), 1, status)      # the last commit of each repository

    def test_two_systems_at_the_same_time(self):
        _, log = self.run_with("""
for i in 1 2 3; do
  echo $i > "$site/A/index.html"; echo $i > "$site/B/index.html"
  elsewhere papers/$i.pdf
  publish A & publish B & wait
done
""")
        self.assertNotIn("UNPUBLISHED", log)
        self.assertEqual((self.published("A/index.html"), self.published("B/index.html")), ("3", "3"))
        self.assertEqual([self.published(f"papers/{i}.pdf") for i in (1, 2, 3)], ["elsewhere"] * 3)
        subjects = [s.split(" from")[0] for s in self.subjects()]
        self.assertEqual((subjects.count("Regenerate A"), subjects.count("Regenerate B")), (3, 3))

    def test_a_push_that_failed_goes_out_with_the_next_one(self):
        """Also at the end of the run, when nothing is left to commit."""
        _, log = self.run_with("""
echo new > "$site/A/index.html"
git -C "$site" remote set-url gitlab /nowhere
publish A
git -C "$site" remote set-url gitlab "%s"
""" % (self.base / f"{SITE}.git"))
        self.assertIn("UNPUBLISHED A", log)
        self.assertEqual(self.published("A/index.html"), "new")
        self.assertEqual([s.split(" from")[0] for s in self.subjects()], ["start", "Regenerate A"])

    def with_a_lane(self, end):
        self.write(self.ws / "set_theory_prover/tools/publish_pdfs_detached.sh", LANE.format(end=end))
        self.write(self.ws / SITE / "library/index.html", "broken\n")
        self.write(self.ws / SITE / "tools/check_html_links.py", CHECKER)
        return self.run_with('echo new > "$site/A/index.html"; publish A')

    def test_the_links_are_checked_when_the_lane_has_published(self):
        status, log = self.with_a_lane("echo 'PASS PDFs' > ../status.txt")
        self.assertEqual([line for line in log.splitlines() if line.startswith("checked:")], ["checked: whole new"])     # once, with the pages of both
        self.assertTrue(status.startswith("PASS"), status + log)

    def test_a_lane_whose_worker_is_gone_is_not_waited_for(self):
        status, log = self.with_a_lane("touch -d '2 minutes ago' ../status.txt")     # it says RUNNING for ever
        self.assertIn("checked: whole new", log)
        self.assertTrue(status.startswith("PASS"), status + log)

    def test_a_failed_test_of_the_website_is_in_the_status(self):
        self.write(self.ws / SITE / "tests/test_other.py", SITE_TEST.format("False"))
        status, _ = self.run_with("publish A")
        self.assertIn("checks: website test_other flagged, gate PASS", status)

    def test_broken_links_of_the_published_site_are_in_the_status(self):
        self.write(self.ws / SITE / "library/index.html", "broken\n")
        self.write(self.ws / SITE / "tools/check_html_links.py", CHECKER)
        status, log = self.run_with('echo new > "$site/A/index.html"; publish A')
        self.assertIn("checked: broken new", log)
        self.assertTrue(status.startswith("PUBLISHED"), status + log)
        self.assertIn("checks: links flagged, gate PASS", status)

    def test_no_run_says_where_it_looked(self):
        for option in ("--status", "--wait"):
            self.write(self.ws / "set_theory_prover/tools/export_site.sh", "")
            self.assertIn(str(self.testing / "runs"), self.script(option).stdout, option)
        self.assertFalse(self.testing.exists())

    @unittest.skipIf(Path("/botworkspace/set_theory_prover/.git").exists(), "the operator's folder comes first")
    def test_a_run_is_found_without_the_variable(self):
        """From the repository and from a worktree of it elsewhere, as in the cloud."""
        prover = self.ws / "set_theory_prover"
        self.git(prover, "add", "-A")
        self.git(prover, "commit", "-qm", "start")
        self.git(prover, "worktree", "add", "-q", str(self.base / "elsewhere/set_theory_prover"))
        run = self.testing / "runs/20270103-020000"
        self.write(run / "status.txt", "PASS 1234567\n")
        self.write(self.testing / "runs/LATEST", f"{run}\n")
        for folder in (self.ws, self.base / "elsewhere"):
            for option in ("--status", "--wait"):
                shown = self.script(option, folder=folder, OBELISK_WS="")
                self.assertEqual(shown.returncode, 0, shown.stdout + shown.stderr)
                self.assertIn(f"run: {run}\nPASS 1234567\n", shown.stdout)


if __name__ == "__main__":
    unittest.main()
