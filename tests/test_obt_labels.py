#!/usr/bin/env python3
"""The labels "discouraged" and the names of variables of theory files: tests/obt_labels.ML."""
import os
import re
import subprocess
import sys
import tempfile
import unittest

REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, REPO)
from tools import theory_files, view_obt  # noqa: E402

LOAD = ["shared/libs/unicodedefs.ML", "shared/libs/display_name.ML", "shared/libs/discouraged_usage.ML",
        "obt/obt_type_checker.ML", "obt/obt_labels.ML"]


def labelled_files():
    found = []
    for folder in ("program", "examples"):
        for path, _, names in os.walk(os.path.join(REPO, folder)):
            for name in sorted(n for n in names if n.endswith(".obt")):
                with open(os.path.join(path, name), encoding="utf-8") as f:
                    if re.search(r"^\s*discouraged\s", f.read(), re.M):
                        found.append(os.path.join(path, name))
    return found


class TestObtLabels(unittest.TestCase):
    def test_labels_and_names(self):
        quoted = lambda s: '"' + "".join(c if c.isascii() and c.isprintable() and c not in '"\\' else "".join(f"\\{b:03d}" for b in c.encode())
                                         for c in s) + '"'
        rows = [f"({quoted(os.path.relpath(p, REPO))}, {quoted(theory_files.Files().whole(p))})" for p in labelled_files()]
        with tempfile.TemporaryDirectory() as tmp:
            files = os.path.join(tmp, "files.ML")
            with open(files, "w", encoding="utf-8") as f:
                f.write("val obt_files = [" + ",\n".join(rows) + "];\n")
            run = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "1500"] +
                                 [a for f in LOAD + [files, "../tests/obt_labels.ML"] for a in ("--use", f)] +
                                 ["--eval", "OS.Process.exit OS.Process.success"], cwd=os.path.join(REPO, "program"),
                                 stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=600)
        out = run.stdout + run.stderr
        self.assertIn("obt_labels: OK", out, "\n".join(line for line in out.splitlines() if "FAILED" in line) or out[-3000:])

    def test_names_on_pages(self):
        """program/shared/libs/marked_names.ML, shared/html/displayed_names.ML"""
        program = (r'val m = DisplayedNames.mark; val s = "a < " ^ m "\\Gamma_1" ^ m "A_{ij}" ^ m "x_1" ^ m "\\pi_{12}"; '
                   r'val () = print ("OUT " ^ DisplayedNames.html s ^ "\nOUT " ^ DisplayedNames.plain s ^ "\n");')
        run = subprocess.run(["poly", "-q", "--error-exit"] + [a for f in ("libs/000_use_all_libs", "html/html_common", "html/displayed_names")
                                                               for a in ("--use", f"shared/{f}.ML")] + ["--eval", program],
                             cwd=os.path.join(REPO, "program"), stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=600)
        self.assertEqual(re.findall("^OUT (.*)", run.stdout, re.M), ["a &lt; Γ<sub>1</sub>A<sub>ij</sub>x_1π<sub>12</sub>", "a < Γ_1A_{ij}x_1π_{12}"],
                         run.stdout[-2000:] + run.stderr)

    def test_view(self):
        text = "Thm t : (Pi (\\Gamma_1 : Nat) -> (f A_{ij} \\Gamma_1)) := x ;\ndiscouraged t : special-case use u ;\n"
        self.assertEqual("".join(t for t, *_ in view_obt.lines_of(text, True)[0]), "Thm t : (Π (Γ_1 : Nat) → (f A_{ij} Γ_1)) ≔ x ;")
        self.assertEqual("".join(t[1] for t in view_obt.read_tokens(text)), text)
        self.assertEqual([t[1] for t in view_obt.read_tokens(text) if t[0] == "other"], [])
        self.assertEqual(view_obt.shown_name("\\lambda_{12}"), "λ_{12}")
        string = 'Thm t : (f "a \\"\\n") := x ;'          # an escape in a string is no Greek letter
        self.assertEqual("".join(t for t, *_ in view_obt.lines_of(string, True)[0]), string.replace(":=", "≔"))


if __name__ == "__main__":
    unittest.main()
