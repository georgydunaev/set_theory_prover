"""Run the real site export (tools/export_site.sh, program/site/export_*.ML) against small generator fixtures.

These tests exercise orchestration and certificate handling, not theorem export.
"""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
import time_limit

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("pedestal_pass", ROOT / "tools/pedestal_pass.py")
kp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(kp)


@unittest.skipUnless(shutil.which("poly"), "Poly/ML is required for exporter integration tests")
class ExportPedestalGateTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        self.repo = self.base / "set_theory_prover"
        self.program = self.repo / "program"
        self.program.mkdir(parents=True)
        (self.repo / "tools").mkdir()
        self.generated = self.base / "obeliskproofassistant.github.io/generated"
        self.generated.mkdir(parents=True)
        self.published = self.generated / "PEDESTAL_PASS.json"
        for folder in ("shared/html", "shared/libs", "nbgt/site", "mktds/site", "base/site", "mktd1/site", "mktd1b/site",
                       "mktd2/site", "mktd3/site", "zfct/site", "rocq/site", "lean3/site", "lean4/site", "hott/site", "dihott/site", "antt/site", "hiobtt/site", "cuagda/site", "simplextt/site",
                       "isabelle/site",
                       "metamath/site"):
            (self.program / folder).mkdir(parents=True)
        # The real html_common.ML loads the system names; the stub below does the same.
        for name in ("shared/html/export_common.ML", "nbgt/site/export_NBGT.ML", "mktds/site/export_MKTDS.ML", "base/site/export_BASE.ML",
                     "mktd1/site/export_MKTD1A.ML", "mktd1b/site/export_MKTD1B.ML", "mktd2/site/export_MKTD2.ML", "mktd3/site/export_MKTD3.ML",
                     "zfct/site/export_ZFCT.ML", "rocq/site/export_ROCQ.ML", "lean3/site/export_LEAN3.ML", "lean4/site/export_LEAN4.ML", "hott/site/export_HoTT.ML", "dihott/site/export_DIHoTT.ML", "antt/site/export_AnTT.ML",
                     "hiobtt/site/export_HiObTT.ML", "cuagda/site/export_CuAgda.ML", "simplextt/site/export_SimplexTT.ML",
                     "isabelle/site/export_ISABELLE.ML",
                     "metamath/site/export_Metamath.ML",
                     "shared/libs/system_names.ML"):
            shutil.copy(ROOT / "program" / name, self.program / name)
        shutil.copy(ROOT / "tools/pedestal_pass.py", self.repo / "tools")
        shutil.copy(ROOT / "tools/export_site.sh", self.repo / "tools")
        # The fixture exports empty theorem reports and the build record used to validate them.
        for name in ("tools/publish_pages.py", "tools/outline_parts.py", "tools/site_sections.py", "tools/render_inputs.py", "tools/step_memory.py",
                     "tools/verify_pedestals.sh", "program/shared/html/symbol_systems.ML"):
            (self.repo / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / name, self.repo / name)
        (self.repo / "tools/check_notation_links.py").write_text("pass\n")
        # stage 1 of MKTD3: export_site.sh writes MKTD3.obt with this tool before the pages of MKTD3
        (self.repo / "tools/mktd3_library_to_obt.py").write_text(
            "import sys\nopen(sys.argv[sys.argv.index('--write') + 1], 'w').close()\n")
        (self.repo / ".gitignore").write_text("build/\n__pycache__/\n")
        (self.program / "shared/html/html_common.ML").write_text('''
use "shared/libs/system_names.ML";
fun write_file path text = let val out = TextIO.openOut path
  in TextIO.output (out, text); TextIO.closeOut out end;
fun resolve_generated_out_dir default =
  case OS.Process.getEnv "OBELISK_GEN_DIR" of
    SOME s => if s = "" then default else s
  | NONE => default;
''')
        (self.program / "mktd1/site/MKTD1A_html_generator.ML").write_text('''
datatype Witness = WitnessDiffers | WitnessMatches;
val fixtureDir = resolve_generated_out_dir "../../obeliskproofassistant.github.io/generated";
val _ = write_file (OS.Path.concat (fixtureDir, "BUILD.json"))
  (valOf (OS.Process.getEnv "FIXTURE_BUILD_JSON"));
val _ = write_file (OS.Path.concat (fixtureDir, "theory_db.json")) "{}";
val _ = write_file (OS.Path.concat (fixtureDir, "MKTD3_library.json")) "{}";
val _ = write_file (OS.Path.concat (fixtureDir, "MKTD2_library.json")) "{}";
fun check_witness (_:string) = WitnessMatches;
val entry_registry : (string * unit) list = [];
fun raw_pedestal_witness (_:string) : unit option = NONE;
fun entry_formula (_:string) : unit option = NONE;
structure Thm = struct fun Stmt_Expression x = x end;
structure Stmt = struct structure Expression = struct fun dStr _ (_:unit) = "" end end;
structure Truth = Stmt;
val dStr_init = ();
val _ = write_file (OS.Path.concat
  (resolve_generated_out_dir "../../obeliskproofassistant.github.io/generated", "ran")) "yes";
''')
        (self.program / "nbgt/site/NBGT_html_generator.ML").write_text('val _ = ();\n')
        (self.program / "base/site/BASE_html_generator.ML").write_text('val _ = ();\n')
        (self.program / "mktd2/site/MKTD2_html_generator.ML").write_text('val _ = ();\n')
        self.mktd3_pages()
        for system in ("ZFCT", "MKTD1B", "MKTDS", "ROCQ", "LEAN3", "LEAN4", "HoTT", "DIHoTT", "AnTT", "HiObTT", "CuAgda", "SimplexTT",
                       "ISABELLE",
                       "Metamath"):
            (self.program / f"{system.lower()}/site/{system}_html_generator.ML").write_text('val _ = ();\n')
        # the times and the memory of these runs are not those of the project
        os.environ["OBELISK_GATE_MEMORY"] = str(self.base / "memory/gate")
        self.addCleanup(os.environ.pop, "OBELISK_GATE_MEMORY")
        kp.git(self.repo, "init", "-q")
        kp.git(self.repo, "config", "user.name", "Test")
        kp.git(self.repo, "config", "user.email", "test@example.invalid")
        self.commit()

    def mktd3_pages(self, body="()"):
        """The program that prints the pages of MKTD3 from its theory file."""
        path = self.program / "obt/site/mktd3_pages.ML"
        path.parent.mkdir(parents=True, exist_ok=True)
        for name in ("shared/libs/000_use_all_libs.ML", "shared/html/minimal_system_pages.ML", "obt/obt_type_checker.ML"):
            (self.program / name).write_text("val _ = ();\n")
        path.write_text(f"structure MKTD3Pages = struct fun publish (_ : string) = {body} end;\n")

    def commit(self):
        kp.git(self.repo, "add", ".")
        kp.git(self.repo, "commit", "-qm", "fixture")

    def gate(self):
        start = self.repo / "build/start.json"
        kp.begin(self.repo, start)
        kp.finish(self.repo, start, "fast")

    def export(self, bypass=False, output_dir=None):
        env = dict(os.environ)
        env["FIXTURE_BUILD_JSON"] = json.dumps({"commit": kp.git(self.repo, "rev-parse", "HEAD").decode().strip()})
        env.pop("OBELISK_SKIP_PEDESTAL_GATE", None)
        env.pop("OBELISK_GEN_DIR", None)
        if bypass:
            env["OBELISK_SKIP_PEDESTAL_GATE"] = "1"
        if output_dir is not None:
            env["OBELISK_GEN_DIR"] = str(output_dir)
        return subprocess.run(["bash", "tools/export_site.sh"],
                              cwd=self.repo, env=env, input="", text=True,
                              capture_output=True, timeout=time_limit.SECONDS)

    def test_clean_pass_exports_and_publishes(self):
        self.gate()
        result = self.export()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue((self.generated / "ran").exists())
        self.assertEqual(kp.read_json(self.published), kp.validate(self.repo))
        # a report that is changed afterwards is no longer the one that the pass describes
        kp.check_reports(self.repo, self.generated)
        (self.generated / "theory_db.json").write_text('{"entries":[]}')
        with self.assertRaisesRegex(ValueError, "report bytes"):
            kp.check_reports(self.repo, self.generated)

    def test_missing_stamp_stops_before_generation(self):
        result = self.export()
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse((self.generated / "ran").exists())

    def test_custom_destination_is_quoted_and_receives_its_certificate(self):
        custom = self.base / "output's $(touch INJECTED) `touch ALSO_INJECTED`"
        custom.mkdir()
        self.published.write_text("unrelated default output")
        self.gate()
        result = self.export(output_dir=custom)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue((custom / "ran").exists())
        self.assertEqual(kp.read_json(custom / "PEDESTAL_PASS.json"), kp.validate(self.repo))
        self.assertEqual(self.published.read_text(), "unrelated default output")
        self.assertFalse((self.generated / "ran").exists())
        self.assertFalse((self.program / "INJECTED").exists())
        self.assertFalse((self.program / "ALSO_INJECTED").exists())

    def test_custom_bypass_removes_only_its_previous_certificate(self):
        custom = self.base / "custom output"
        custom.mkdir()
        (custom / "PEDESTAL_PASS.json").write_text("old custom certificate")
        self.published.write_text("unrelated default output")
        result = self.export(bypass=True, output_dir=custom)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue((custom / "ran").exists())
        self.assertFalse((custom / "PEDESTAL_PASS.json").exists())
        self.assertEqual(self.published.read_text(), "unrelated default output")

    def test_uncommitted_sources_stop_before_generation(self):
        self.gate()
        (self.program / "changed.ML").write_text("val x = 1;")
        result = self.export()
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse((self.generated / "ran").exists())

    def test_bypass_never_publishes_previous_certificate(self):
        self.gate()
        self.published.write_text("old certificate")
        result = self.export(bypass=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue((self.generated / "ran").exists())
        self.assertFalse(self.published.exists())

    def test_source_change_during_generation_removes_certificate(self):
        self.mktd3_pages('write_file "new-source.ML" "val x = 1;"')
        self.commit()
        self.gate()
        self.published.write_text("old certificate")
        result = self.export()
        self.assertNotEqual(result.returncode, 0)
        self.assertTrue((self.program / "new-source.ML").exists(), result.stdout + result.stderr)
        self.assertFalse(self.published.exists())

    def test_generator_failure_removes_old_certificate(self):
        self.mktd3_pages('raise Fail "fixture"')
        self.commit()
        self.gate()
        self.published.write_text("old certificate")
        result = self.export()
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(self.published.exists())

    # The systems are independent processes. [WHY] A stand-in for poly: only one
    # Poly/ML may run in a small container, and the tests are about the script, not about SML.
    SYSTEMS = ["ZFCT", "NBGT", "MKTDS", "MKTD1A", "MKTD1B", "MKTD2", "MKTD3", "BASE", "ROCQ", "LEAN3", "LEAN4", "HoTT", "DIHoTT", "AnTT", "HiObTT", "CuAgda", "SimplexTT",
               "ISABELLE",
               "Metamath"]

    def stand_in(self, body, budget, *arguments):
        """Run the export with a poly that is `body`, a Python program with SYSTEM, STAGE and LOG."""
        bin_dir = self.base / "bin"
        bin_dir.mkdir(exist_ok=True)
        (bin_dir / "poly").write_text(
            f"#!{sys.executable}\nimport os, re, sys, time\n"
            "SYSTEM = re.search(r'export_(\\w+)\\.ML', ' '.join(sys.argv)).group(1)\n"
            f"STAGE, LOG = os.environ['OBELISK_STAGE_DIR'], {str(self.base / 'log')!r}\n"
            "def log(what):\n    with open(LOG, 'a') as f: f.write(f'{what} {SYSTEM}\\n')\n" + body)
        (bin_dir / "poly").chmod(0o755)
        self.gate()
        env = dict(os.environ, PATH=f"{bin_dir}:{os.environ['PATH']}", OBELISK_EXPORT_BUDGET_MB=str(budget))
        for name in ("OBELISK_SKIP_PEDESTAL_GATE", "OBELISK_GEN_DIR"):
            env.pop(name, None)
        result = subprocess.run(["bash", "tools/export_site.sh", *arguments], cwd=self.repo, env=env, text=True,
                                stdin=subprocess.DEVNULL, capture_output=True, timeout=time_limit.SECONDS)
        return result, [line.split() for line in (self.base / "log").read_text().splitlines()]

    PAGE = ("log('start'); time.sleep(0.4)\n"
            "open(f'{STAGE}/{SYSTEM}_index.html', 'w').write(f'<body>{SYSTEM}</body>')\nlog('end')\n"
            "if SYSTEM == 'MKTD1A': open(f'{STAGE}/theory_db.json', 'w').write('{}')\n"
            "if SYSTEM in ('MKTD2', 'MKTD3'): open(f'{STAGE}/{SYSTEM}_library.json', 'w').write('{}')\n")

    BUILD = ("if SYSTEM == 'MKTD1A': open(f'{STAGE}/BUILD.json', 'w').write("
             "'{\"commit\": \"' + os.popen('git rev-parse HEAD').read()[:7] + '\"}')\n")

    @staticmethod
    def most_at_once(events):
        now = most = 0
        for what, _ in events:
            now += 1 if what == "start" else -1
            most = max(most, now)
        return most

    def test_systems_run_in_parallel_within_the_memory_budget(self):
        # [WHY] 3 s: on a busy machine the last system starts more than 0.4 s after the first one.
        _, events = self.stand_in(self.PAGE.replace("time.sleep(0.4)", "time.sleep(3)"), 20000)
        self.assertEqual(self.most_at_once(events), len(self.SYSTEMS))
        for system in self.SYSTEMS:
            self.assertTrue((self.generated.parent / system / "index.html").exists(), system)

    def test_named_systems_are_exported_alone(self):
        result, events = self.stand_in(self.PAGE, 20000, "--only", "ROCQ LEAN4")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual({system for _, system in events}, {"ROCQ", "LEAN4"})
        self.assertEqual(self.most_at_once(events), 2)
        self.assertTrue((self.generated.parent / "LEAN4/index.html").exists())

    # [WHY] A stand-in for strace: the gate runs these tests under strace, and a traced program cannot be traced again.
    # It writes down one file, the one that the system is said to open; the real trace is read in test_step_memory.
    STRACE = """#!{python}
import os, re, subprocess, sys
command = sys.argv[1:]
file = command[command.index('-o') + 1] if '-o' in command else None
while command[0].startswith('-') or command[0] in ('none', 'trace=none', 'signal=none', '4096', file) or 'openat' in command[0]:
    command.pop(0)
if file:
    system = os.path.basename(file).split('.')[0]
    for name in ['shared/libs/system_names.ML'] + (['base/x.ML'] if system in ('BASE', 'MKTDS') else []):
        with open(file, 'a') as out:
            print(f'7 openat(AT_FDCWD</x>, "x", O_RDONLY) = 3<{{os.path.join("{program}", name)}}>', file=out)
sys.exit(subprocess.run(command).returncode)
"""

    def test_changed_renders_only_what_changed(self):
        """--changed: nothing the second time; after a change, the systems that read the changed file or whose published
        pages were edited; every system without a trace."""
        (self.base / "bin").mkdir()
        strace = self.base / "bin/strace"
        strace.write_text(self.STRACE.format(python=sys.executable, program=self.program))
        strace.chmod(0o755)

        def rendered():
            (self.base / "log").write_text("")
            result = subprocess.run(["bash", "tools/export_site.sh", "--changed"], cwd=self.repo, env=env, text=True,
                                    stdin=subprocess.DEVNULL, capture_output=True, timeout=time_limit.SECONDS)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            return {line.split()[1] for line in (self.base / "log").read_text().splitlines()}

        (self.repo / ".gitignore").write_text("build/\n")
        (self.program / "base/x.ML").write_text("")
        (self.program / "base/y.ML").write_text("")
        git = ["git", "-C", str(self.repo), "-c", "user.name=t", "-c", "user.email=t@example.invalid"]
        subprocess.run([*git, "add", "-A"], check=True)
        subprocess.run([*git, "commit", "-qm", "files"], check=True)
        self.stand_in(self.PAGE + self.BUILD, 20000)
        env = dict(os.environ, PATH=f"{self.base / 'bin'}:{os.environ['PATH']}", OBELISK_EXPORT_BUDGET_MB="20000",
                   OBELISK_SKIP_PEDESTAL_GATE="1")
        env.pop("OBELISK_GEN_DIR", None)
        rendered()
        subprocess.run([*git, "commit", "-q", "--allow-empty", "-m", "nothing"], check=True)
        self.assertEqual(rendered(), set())
        head = subprocess.check_output(["git", "-C", str(self.repo), "rev-parse", "HEAD"], text=True)
        self.assertTrue(head.startswith(json.loads((self.generated / "BUILD.json").read_text())["commit"]))
        (self.program / "base/y.ML").write_text("val nobody_reads_it = ();\n")
        self.assertEqual(rendered(), set())
        (self.program / "base/x.ML").write_text("val changed = ();\n")
        self.assertEqual(rendered(), {"BASE", "MKTDS"})
        (self.generated.parent / "ROCQ/ROCQ_index.html").write_text("edited by hand")
        self.assertEqual(rendered(), {"ROCQ"})
        (self.program / "shared/libs/system_names.ML").write_text("val changed = ();\n")
        strace.write_text("#!/bin/sh\nexit 1\n")
        self.assertEqual(rendered(), set(self.SYSTEMS))
        self.assertEqual(rendered(), set(self.SYSTEMS))

    def test_each_system_is_published_before_the_next_one_starts(self):
        """With one system at a time, the command of OBELISK_ON_PUBLISHED runs after each of them."""
        hook = self.base / "hook"
        hook.write_text(f'#!/bin/sh\ntest -e "{self.generated.parent}/$1/index.html" && echo "published $1" >> "{self.base}/log"\n')
        hook.chmod(0o755)
        os.environ["OBELISK_ON_PUBLISHED"] = str(hook)
        self.addCleanup(os.environ.pop, "OBELISK_ON_PUBLISHED")
        _, events = self.stand_in(self.PAGE, 0)
        self.assertEqual([what for what, _ in events], ["start", "end", "published"] * len(self.SYSTEMS))
        self.assertEqual(sorted(s for what, s in events if what == "end"), sorted(self.SYSTEMS))

    def test_a_failed_link_check_has_its_own_status(self):
        """The systems are published then, so the site run goes on and reports it (tools/regen_site_detached.sh)."""
        (self.repo / "tools/check_notation_links.py").write_text("raise SystemExit(1)\n")
        self.commit()
        result, _ = self.stand_in(self.PAGE + self.BUILD, 20000)
        self.assertEqual(result.returncode, 4, result.stdout + result.stderr)
        # the reports are new, so they are not called stale; there is no certificate
        self.assertTrue((self.generated / "REPORT_FINGERPRINT.json").exists())
        self.assertFalse(self.published.exists())

    def test_a_failed_system_does_not_stop_the_others(self):
        old = self.generated.parent / "MKTD3/MKTD3_index.html"
        old.parent.mkdir()
        old.write_text("<body>old</body>")
        result, _ = self.stand_in("if SYSTEM == 'MKTD3':\n    print('broken'); sys.exit(1)\n" + self.PAGE, 20000)
        self.assertEqual(result.returncode, 3, result.stdout + result.stderr)
        self.assertIn("[MKTD3] broken", result.stdout)
        self.assertIn("FAILED systems: MKTD3;", result.stderr)
        self.assertEqual(old.read_text(), "<body>old</body>")
        for system in set(self.SYSTEMS) - {"MKTD3"}:
            self.assertTrue((self.generated.parent / system / "index.html").exists(), system)
        self.assertFalse(self.published.exists())


if __name__ == "__main__":
    unittest.main()
