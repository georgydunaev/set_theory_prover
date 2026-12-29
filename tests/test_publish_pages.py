"""tools/publish_pages.py on small stages: short names, ownership, and failure with a retained stage."""
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import unittest
import time_limit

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

    def publish(self, owner, stage, **options):
        return subprocess.run([sys.executable, str(TOOL), owner, str(stage), str(self.root)],
                              capture_output=True, text=True, timeout=time_limit.SECONDS, **options)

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

    def test_big_outline_has_parts_and_old_ones_go(self):
        rows = "".join(f'<details class="ol-sec" open><summary class="ol-head">S{i} (1)</summary><span id="r{i}">{"x" * 300_000}'
                       '</span></details>' for i in range(4))
        outline = ('<html><head><title>MKTD2 outline</title></head><body><main><div class="outline">' + rows +
                   '</div></main></body></html>')
        for text, names in ((outline, ["outline-2.html", "outline-3.html", "outline-4.html", "outline.html"]),
                            ("<body>small</body>", ["outline.html"])):
            result = self.publish("MKTD2", self.stage({"MKTD2_outline.html": text}))
            self.assertEqual(result.returncode, 0, result.stderr)
            tree = self.site / "MKTD2"
            self.assertEqual(sorted(p.name for p in tree.iterdir() if p.is_symlink()), names)
            self.assertEqual(len(list(tree.iterdir())), 2 * len(names))

    def test_nbgt_page_keeps_the_other_trees_and_links_to_them(self):
        other = self.site / "MKTD1A/MKTD1A_index.html"
        stale = self.site / "NBGT/old.html"
        for path in (other, stale):
            path.parent.mkdir()
            path.write_text("<body></body>")
        stage = self.stage({"NBGT_index.html": '<body><a href="MKTD1A_index.html">1</a>'
                                               '<a href="glossary.html">g</a></body>'})
        result = self.publish("NBGT", stage)
        self.assertEqual(result.returncode, 0, result.stderr)
        page = (self.site / "NBGT/index.html").read_text()
        self.assertIn('data-theory="NBGT"', page)
        self.assertIn('href="../MKTD1A/index.html"', page)
        self.assertIn('href="../glossary/nbgt.html"', page)
        self.assertTrue(other.is_file())
        self.assertFalse(stale.exists())

    def test_a_theory_without_a_pedestal_has_a_tree_of_its_own(self):
        for system in ("ZFCT", "MKTD1B", "ROCQ", "LEAN3", "LEAN4", "HoTT", "DIHoTT", "AnTT", "HiObTT", "CuAgda", "SimplexTT",
                       "ISABELLE",
                       "Metamath"):
            with self.subTest(system=system):
                link = f'<body><a href="{system}_outline.html#union">outline</a><a href="glossary.html">Glossary</a></body>'
                result = self.publish(system, self.stage({f"{system}_outline.html": "<body>outline</body>",
                                                          f"{system}_index.html": link,
                                                          f"{system}/axioms/union.html": "<body>union</body>"}))
                self.assertEqual(result.returncode, 0, result.stderr)
                page = (self.site / system / "index.html").read_text()
                self.assertIn('href="outline.html#union"', page)
                self.assertIn(f'href="../glossary/{"mktd1" if system == "MKTD1B" else system.lower()}.html"', page)
                self.assertTrue((self.site / system / "outline.html").is_symlink())
                self.assertTrue((self.site / system / "axioms/union.html").is_file())

    def test_links_to_entries_lead_to_the_page_of_the_entry(self):
        report = '{"entries": [{"name": "thm_a", "num": "3.07"}]}'
        link = '<body><a href="MKTD1A_entries.html#thm_a">a</a><a href="MKTD1A_entries.html#sec-3">all</a></body>'
        stage = self.stage({"theory_db.json": report, "MKTD1A_entries.html": "<body>index</body>",
                            "proofs/thm_a.html": '<body><a href="../MKTD1A_entries.html#thm_a">a</a></body>',
                            "metatheory.html": link})
        stale = self.site / "MKTD1A/sections/sec-3.html"
        stale.parent.mkdir(parents=True)
        stale.write_text("<body></body>")
        result = self.publish("MKTD1A", stage)
        self.assertEqual(result.returncode, 0, result.stderr)
        tree = self.site / "MKTD1A"
        self.assertIn('href="theorems/thm_a.html"', (tree / "metatheory.html").read_text())
        self.assertIn('href="entries.html#sec-3"', (tree / "metatheory.html").read_text())
        self.assertIn('href="thm_a.html"', (tree / "theorems/thm_a.html").read_text())
        self.assertFalse(stale.exists())
        # the other systems use the published report
        other = self.publish("MKTD2", self.stage({"MKTD2_index.html": link}))
        self.assertEqual(other.returncode, 0, other.stderr)
        self.assertIn('href="../MKTD1A/theorems/thm_a.html"', (self.site / "MKTD2/index.html").read_text())

    def test_failure_keeps_the_stage_and_names_a_retry_command(self):
        stage = self.stage({"MKTD3_index.html": "<body>index</body>"})
        # [WHY] A file size limit of 0 stands for a full disk: every write fails. A folder without write
        # permission does not stop root, the user of a cloud session.
        result = self.publish("MKTD3", stage,
                              preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_FSIZE, (0, 0)))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("retained stage: " + str(stage), result.stderr)
        self.assertIn("retry: python3", result.stderr)
        self.assertTrue((stage / "MKTD3_index.html").is_file())
        self.assertFalse((self.site / "MKTD3").exists())
        retry = self.publish("MKTD3", stage)
        self.assertEqual(retry.returncode, 0, retry.stderr)
        self.assertTrue((self.site / "MKTD3/index.html").is_symlink())


if __name__ == "__main__":
    unittest.main()
