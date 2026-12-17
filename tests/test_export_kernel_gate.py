"""Run the real site export (tools/export_site.sh, program/site/export_*.ML) against small generator fixtures.

These tests exercise orchestration and certificate handling, not theorem export.
"""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("kernel_pass", ROOT / "tools/kernel_pass.py")
kp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(kp)


@unittest.skipUnless(shutil.which("poly"), "Poly/ML is required for exporter integration tests")
class ExportKernelGateTests(unittest.TestCase):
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
        self.published = self.generated / "KERNEL_PASS.json"
        for folder in ("shared/html", "shared/libs", "nbgt/site", "base/site", "mktd1/site",
                       "mktd2/site", "mktd3/site", "zfct/site"):
            (self.program / folder).mkdir(parents=True)
        # The real html_common.ML loads the system names; the stub below does the same.
        for name in ("shared/html/export_common.ML", "nbgt/site/export_NBGT.ML", "base/site/export_BASE.ML",
                     "mktd1/site/export_MKTD1.ML", "mktd2/site/export_MKTD2.ML", "mktd3/site/export_MKTD3.ML",
                     "zfct/site/export_ZFCT.ML",
                     "shared/libs/system_names.ML"):
            shutil.copy(ROOT / "program" / name, self.program / name)
        shutil.copy(ROOT / "tools/kernel_pass.py", self.repo / "tools")
        shutil.copy(ROOT / "tools/export_site.sh", self.repo / "tools")
        # The fixture exports empty theorem reports and the build record used to validate them.
        (self.repo / "tools/check_notation_links.py").write_text("pass\n")
        (self.repo / ".gitignore").write_text("build/\n")
        (self.program / "shared/html/html_common.ML").write_text('''
use "shared/libs/system_names.ML";
fun write_file path text = let val out = TextIO.openOut path
  in TextIO.output (out, text); TextIO.closeOut out end;
fun resolve_generated_out_dir default =
  case OS.Process.getEnv "OBELISK_GEN_DIR" of
    SOME s => if s = "" then default else s
  | NONE => default;
''')
        (self.program / "mktd1/site/MKTD1_html_generator.ML").write_text('''
datatype Witness = WitnessDiffers | WitnessMatches;
val fixtureDir = resolve_generated_out_dir "../../obeliskproofassistant.github.io/generated";
val _ = write_file (OS.Path.concat (fixtureDir, "BUILD.json"))
  (valOf (OS.Process.getEnv "FIXTURE_BUILD_JSON"));
val _ = write_file (OS.Path.concat (fixtureDir, "theory_db.json")) "{}";
val _ = write_file (OS.Path.concat (fixtureDir, "MKTD3_library.json")) "{}";
val _ = write_file (OS.Path.concat (fixtureDir, "MKTD2_library.json")) "{}";
fun check_witness (_:string) = WitnessMatches;
val entry_registry : (string * unit) list = [];
fun raw_kernel_witness (_:string) : unit option = NONE;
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
        (self.program / "mktd3/site/MKTD3_html_generator.ML").write_text('val _ = ();\n')
        (self.program / "zfct/site/ZFCT_html_generator.ML").write_text('val _ = ();\n')
        kp.git(self.repo, "init", "-q")
        kp.git(self.repo, "config", "user.name", "Test")
        kp.git(self.repo, "config", "user.email", "test@example.invalid")
        self.commit()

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
        env.pop("OBELISK_SKIP_KERNEL_GATE", None)
        env.pop("OBELISK_GEN_DIR", None)
        if bypass:
            env["OBELISK_SKIP_KERNEL_GATE"] = "1"
        if output_dir is not None:
            env["OBELISK_GEN_DIR"] = str(output_dir)
        return subprocess.run(["bash", "tools/export_site.sh"],
                              cwd=self.repo, env=env, input="", text=True,
                              capture_output=True, timeout=60)

    def test_clean_pass_exports_and_publishes(self):
        self.gate()
        result = self.export()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue((self.generated / "ran").exists())
        self.assertEqual(kp.read_json(self.published), kp.validate(self.repo))

    def test_changed_report_invalidates_export_evidence(self):
        self.gate()
        result = self.export()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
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
        self.assertEqual(kp.read_json(custom / "KERNEL_PASS.json"), kp.validate(self.repo))
        self.assertEqual(self.published.read_text(), "unrelated default output")
        self.assertFalse((self.generated / "ran").exists())
        self.assertFalse((self.program / "INJECTED").exists())
        self.assertFalse((self.program / "ALSO_INJECTED").exists())

    def test_custom_bypass_removes_only_its_previous_certificate(self):
        custom = self.base / "custom output"
        custom.mkdir()
        (custom / "KERNEL_PASS.json").write_text("old custom certificate")
        self.published.write_text("unrelated default output")
        result = self.export(bypass=True, output_dir=custom)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue((custom / "ran").exists())
        self.assertFalse((custom / "KERNEL_PASS.json").exists())
        self.assertEqual(self.published.read_text(), "unrelated default output")

    def test_dirty_sources_stop_before_generation(self):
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
        (self.program / "mktd3/site/MKTD3_html_generator.ML").write_text(
            'val _ = write_file "new-source.ML" "val x = 1;";\n')
        self.commit()
        self.gate()
        self.published.write_text("old certificate")
        result = self.export()
        self.assertNotEqual(result.returncode, 0)
        self.assertTrue((self.generated / "ran").exists())
        self.assertFalse(self.published.exists())

    def test_generator_failure_removes_old_certificate(self):
        (self.program / "mktd3/site/MKTD3_html_generator.ML").write_text('val _ = raise Fail "fixture";\n')
        self.commit()
        self.gate()
        self.published.write_text("old certificate")
        result = self.export()
        self.assertNotEqual(result.returncode, 0)
        self.assertFalse(self.published.exists())


if __name__ == "__main__":
    unittest.main()
