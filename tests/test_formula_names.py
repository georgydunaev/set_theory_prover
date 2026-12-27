"""Names of the subformulas of a derivation page (program/shared/html/formula_names.ML, #8434).

A name must stand for exactly the text of its entry: with every name replaced by its entry, the page shows
the lines that went in."""
import json
import os
import subprocess
import tempfile
import unittest

REPO = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
LOAD = ["shared/libs/000_use_all_libs.ML", "shared/html/html_common.ML", "shared/html/formula_names.ML"]
MAIN = '''
val lines = String.fields (fn c => c = #"\\n") (let val i = TextIO.openIn "%s" in TextIO.inputAll i before TextIO.closeIn i end);
val t = FormulaNames.table ();
val added = List.map (FormulaNames.add t) lines;
val {pieces, entries} = FormulaNames.written t;
fun json line = "[" ^ String.concatWith "," (List.map (fn FormulaNames.Text s => "\\"" ^ json_escape s ^ "\\""
                                                        | FormulaNames.Name n => Int.toString n) line) ^ "]";
fun list xs = "[" ^ String.concatWith "," (List.map json xs) ^ "]";
val out = TextIO.openOut "%s";
val _ = TextIO.output (out, "[" ^ list (List.map pieces added) ^ "," ^ list entries ^ "]");
val _ = TextIO.closeOut out;
val _ = OS.Process.exit OS.Process.success;
'''


def write(lines):
    """The lines and the entries as pieces: a string is text, a number the position of an entry."""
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
            return json.load(f)


def expand(shown, entries):
    """Entries use only earlier entries, so they are expanded in order."""
    full = []

    def text(line):
        return "".join(piece if isinstance(piece, str) else full[piece - 1] for piece in line)
    for entry in entries:
        full.append(text(entry))
    return [text(line) for line in shown]


class TestFormulaNames(unittest.TestCase):
    inner = "(" + "a < b & " * 8 + "{x|x = c})"

    def test_long_page(self):
        outer = f"P({self.inner} => {self.inner})"
        once = "(" + "y = z & " * 10 + "q)"
        lines = [f"(T,[] |- {outer})", f"(T,[] |- {outer} or {self.inner})", f"(T,[] |- {once})", "(short) & (short)",
                 f"unmatched ] {outer}", "§1 \x011\x03 C1"] + ["(x" + str(n) * 60 + ")" for n in range(2000)]
        shown, entries = write(lines)
        self.assertEqual(expand(shown, entries), [line.replace("\x01", "").replace("\x03", "") for line in lines])
        self.assertEqual(len(entries), 2)           # the inner and the outer formula, nothing that occurs once
        self.assertEqual(shown[2], [lines[2]])
        self.assertEqual(shown[3], [lines[3]])
        self.assertEqual(shown[5], ["§1 1 C1"])      # text that looks like a name is text (json_escape drops the controls)

    def test_short_page_is_written_out(self):
        lines = [f"(T,[] |- {self.inner})", f"(T,[] |- not {self.inner})"]
        shown, entries = write(lines)
        self.assertEqual(entries, [])
        self.assertEqual(shown, [[line] for line in lines])


if __name__ == "__main__":
    unittest.main()
