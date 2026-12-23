#!/usr/bin/env python3
"""Write the site's pages of the programs that are theory files (.obt), and their list in about.html.

  python3 tools/compiler_pages.py SITE      # SITE: a checkout of obeliskproofassistant.github.io

Writes SITE/compiler/NAME.obt and NAME.html for each program below, and the list between the two marks
in SITE/about.html; the text around the marks is written by hand. Run by tools/publish_pdfs_detached.sh.
[WHY] The list of programs has one place, PROGRAMS. A file that is missing stops the run.
"""
import html
import shutil
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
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
    rows = []
    for source, title, what in PROGRAMS:
        name = Path(source).stem
        shutil.copyfile(REPO / source, folder / f"{name}.obt")
        subprocess.run([sys.executable, REPO / "tools/view_obt.py", folder / f"{name}.obt", "--html", folder / f"{name}.html",
                        "--style", "../css/site.css"],
                       check=True, stdout=subprocess.DEVNULL)
        rows.append(f'            <li>\n            <a class="obk-link" href="compiler/{name}.html" target="_top">{html.escape(title)}</a>'
                    f' (<a class="obk-link" href="compiler/{name}.obt" target="_top">.obt</a>): {html.escape(what)}\n            </li>')
    new = "\n".join([BEGIN, '        <ul class="obk-ul">', *rows, "        </ul>", "        " + END])
    about.write_text(text[:text.index(BEGIN)] + new + text[text.index(END) + len(END):], encoding="utf-8")
    print(f"compiler_pages: {len(PROGRAMS)} programs")
    return 0


if __name__ == "__main__":
    sys.exit(main())
