#!/usr/bin/env python3
"""Write the site's pages of the programs that are theory files (.obt), and their list in about.html.

  python3 tools/compiler_pages.py SITE      # SITE: a checkout of obeliskproofassistant.github.io

Writes SITE/compiler/NAME.obt and NAME.html for each program below, the same for each file they use, in
SITE/compiler/std/ for the standard library, and the list between the two marks in SITE/about.html; the text
around the marks is written by hand. Run by tools/publish_pdfs_detached.sh.
[WHY] The list of programs has one place, PROGRAMS. A file that is missing stops the run.
[WHY] A page shows what its program prints, above the text. The output is the one that tools/build_tutorials.sh
captured from a run (docs/explain/tutorials/out_*.tex), so this script needs no Poly/ML.
"""
import html
import os
import re
import shutil
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO))
from tools import theory_files, view_obt  # noqa: E402

STD = REPO / "program" / "obt" / "std"
CAPTURED = re.compile(r"\\begin\{lstlisting\}\[style=output\]\n(.*)\(exit code 0\)\n\\end\{lstlisting\}\n", re.S)
# file -> (the command, the captured output): tools/build_tutorials.sh
RUNS = {
    "examples/obt/hello.obt": ("./obelisk run hello.obt", "out_program_hello.tex"),
    "examples/obt/calculator.obt": ("printf '12 + 30\\n6 * 8\\n\\n' | ./obelisk run calculator.obt", "out_program_calculator.tex"),
    "examples/tutorial/obt_first_program.obt": ("echo 'Hello, reader' | ./obelisk run obt_first_program.obt", "out_program_first.tex"),
}
BEGIN, END = "<!-- compiler-programs: written by set_theory_prover/tools/compiler_pages.py -->", "<!-- /compiler-programs -->"
# (file, title, what it does)
PROGRAMS = [
    ("examples/obt/hello.obt", "Hello, World!", "prints one line"),
    ("examples/obt/calculator.obt", "Calculator", "adds and multiplies unsigned integers of any size, line by line"),
    ("examples/tutorial/obt_first_program.obt", "Capital letters", "repeats what is typed in capital letters; the program of the tutorial"),
    ("examples/obt/programs.obt", "Small functions", "sums, products and lists of numbers, with theorems about their values"),
    ("program/obt/obt_type_checker.obt", "Checker and compiler", "checks theory files and translates them to Standard ML, its own file too"),
    ("program/obt/programs/check.obt", "Type checker, executable", "the type checker as a program that reads a theory file and prints a line for every block"),
    ("program/obt/programs/compile.obt", "Compiler, executable", "the compiler as a program that reads a theory file and prints the Standard ML program"),
]


def place(path):
    """The file of the site, below compiler/, for a theory file of the repository."""
    return Path("std" if path.parent == STD else "") / path.name


def output_of(source):
    """What the program prints, as HTML; nothing for a file without a captured run."""
    if source not in RUNS:
        return ""
    command, captured = RUNS[source]
    found = CAPTURED.fullmatch((REPO / "docs/explain/tutorials" / captured).read_text(encoding="utf-8"))
    if not found:
        raise ValueError(f"{captured}: no output of a run that ended with exit code 0")
    return (f'<p>What it prints:</p>\n<pre class="run"><span class="mark">$ {html.escape(command)}</span>\n'
            f"{html.escape(found[1])}</pre>\n<p>The program:</p>\n")


def write_page(path, folder, above):
    """The theory file and its page; its `use` lines name the files of the site."""
    target = folder / place(path)
    target.parent.mkdir(exist_ok=True)

    def renamed(line):
        used = theory_files.USE.match(line)
        if not used:
            return line
        there = folder / place((path.parent / used[1]).resolve())
        return line.replace(used[1], os.path.relpath(there, target.parent), 1)
    text = "\n".join(renamed(line) for line in path.read_text(encoding="utf-8").split("\n"))
    target.write_text(text, encoding="utf-8")
    return target, text, above


def main():
    if len(sys.argv) != 2 or not (Path(sys.argv[1]) / "about.html").is_file():
        print(__doc__, file=sys.stderr)
        return 2
    site = Path(sys.argv[1])
    about = site / "about.html"
    text = about.read_text(encoding="utf-8")
    if text.count(BEGIN) != 1 or text.count(END) != 1 or text.index(BEGIN) > text.index(END):
        print(f"compiler_pages: the marks of the list are not in {about}", file=sys.stderr)
        return 1
    folder = site / "compiler"
    shutil.rmtree(folder, ignore_errors=True)
    folder.mkdir()
    rows, sources = [], {}
    files = theory_files.Files()
    for source, _, _ in PROGRAMS:
        for path in files.closure(REPO / source):
            sources.setdefault(Path(path), "")
        sources[(REPO / source).resolve()] = output_of(source)
    if len({place(p) for p in sources}) != len(sources):
        print("compiler_pages: two files have the same name", file=sys.stderr)
        return 1
    written = [write_page(path, folder, above) for path, above in sources.items()]
    # [WHY] after all texts are written: a page links the names of the files it uses
    for target, source_text, above in written:
        style = os.path.relpath(site / "css" / "site.css", target.parent)
        target.with_suffix(".html").write_text(
            view_obt.page(view_obt.lines_of(source_text, True), target.name, True, style,
                          view_obt.links_of(str(target), source_text, True), above),
            encoding="utf-8")
    for source, title, what in PROGRAMS:
        name = Path(source).stem
        rows.append(f'            <li>\n            <a class="obk-link" href="compiler/{name}.html" target="_top">{html.escape(title)}</a>'
                    f' (<a class="obk-link" href="compiler/{name}.obt" target="_top">.obt</a>): {html.escape(what)}\n            </li>')
    new = "\n".join([BEGIN, '        <ul class="obk-ul">', *rows, "        </ul>", "        " + END])
    about.write_text(text[:text.index(BEGIN)] + new + text[text.index(END) + len(END):], encoding="utf-8")
    print(f"compiler_pages: {len(PROGRAMS)} programs")
    return 0


if __name__ == "__main__":
    sys.exit(main())
