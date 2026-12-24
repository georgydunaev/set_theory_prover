"""Names of the subformulas of a derivation page (program/shared/html/formula_names.ML, #8434).

A name must stand for exactly the text of its entry: with every name replaced by its entry, the page shows
the lines that went in."""
import html
import os
import re
import subprocess
import tempfile
import unittest

REPO = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
LOAD = ["shared/libs/000_use_all_libs.ML", "shared/html/html_common.ML", "shared/html/formula_names.ML"]
MAIN = '''
val lines = String.fields (fn c => c = #"\\n") (let val i = TextIO.openIn "%s" in TextIO.inputAll i before TextIO.closeIn i end);
val t = FormulaNames.table ();
val added = List.map (FormulaNames.add t) lines;
val shown = FormulaNames.shownNumbers t;
fun linked _ = "";
val out = TextIO.openOut "%s";
val _ = TextIO.output (out, String.concatWith "\\n" (List.map (FormulaNames.html t shown linked) added) ^
                            "\\n" ^ FormulaNames.entries t shown linked);
val _ = TextIO.closeOut out;
val _ = OS.Process.exit OS.Process.success;
'''
NAME = re.compile(r'<a href="#f(\d+)">[^<]*</a>')


def write(lines):
    """The lines as the page shows them, and the entries by number."""
    with tempfile.TemporaryDirectory() as folder:
        source, target = os.path.join(folder, "in"), os.path.join(folder, "out")
        with open(source, "w", encoding="utf-8") as f:
            f.write("\n".join(lines))
        script = "".join(f'use "{name}";\n' for name in LOAD) + MAIN % (source, target)
        result = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "1500"], input=script, text=True,
                                capture_output=True, cwd=os.path.join(REPO, "program"), timeout=110)
        if result.returncode:
            raise AssertionError(result.stdout[-2000:] + result.stderr[-2000:])
        with open(target, encoding="utf-8") as f:
            shown = f.read().split("\n")
    entries = dict(re.findall(r'<div[^>]* id="f(\d+)">[^<]*<code>(.*?)</code></div>', "\n".join(shown[len(lines):])))
    return shown[:len(lines)], entries


def expand(shown, entries):
    """Entries use only earlier entries, so they are expanded in order."""
    full = {}
    for number in sorted(entries, key=int):
        full[number] = NAME.sub(lambda m: full[m[1]], entries[number])
    return [html.unescape(NAME.sub(lambda m: full[m[1]], line)) for line in shown]


class TestFormulaNames(unittest.TestCase):
    inner = "(" + "a < b & " * 8 + "{x|x = c})"

    def test_long_page(self):
        outer = f"P({self.inner} => {self.inner})"
        once = "(" + "y = z & " * 10 + "q)"
        lines = [f"(T,[] |- {outer})", f"(T,[] |- {outer} or {self.inner})", f"(T,[] |- {once})", "(short) & (short)",
                 f"unmatched ] {outer}"] + ["(x" + str(n) * 60 + ")" for n in range(2000)]
        shown, entries = write(lines)
        self.assertEqual(expand(shown, entries), lines)
        self.assertEqual(len(entries), 2)           # the inner and the outer formula, nothing that occurs once
        self.assertIn(html.escape(once), shown[2])
        self.assertEqual(html.unescape(shown[3]), lines[3])

    def test_short_page_is_written_out(self):
        lines = [f"(T,[] |- {self.inner})", f"(T,[] |- not {self.inner})"]
        shown, entries = write(lines)
        self.assertEqual(entries, {})
        self.assertEqual([html.unescape(line) for line in shown], lines)


if __name__ == "__main__":
    unittest.main()
