"""The labels [.mktd1], [.mktd3], ... beside the links to PDFs: where a system has formalised a part of the document.

The only source is docs/reference/formalised.tsv. Used by tools/papers_index.py and tools/math_entries.py."""
import html
import os
import shutil
import sys

from site_sections import TITLE

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from tools import view_obt  # noqa: E402


def table(name):
    """The rows of docs/reference/<name>.tsv."""
    with open(os.path.join(REPO, "docs/reference", name + ".tsv"), encoding="utf-8") as f:
        return [line.rstrip("\n").split("\t") for line in f if line.strip() and not line.startswith("#")]


def publish_texts(site):
    """Write <site>/texts/: every file of texts/ as .obt and as a page that shows it."""
    source, target = os.path.join(REPO, "texts"), os.path.join(site, "texts")
    shutil.rmtree(target, ignore_errors=True)
    shutil.copytree(source, target, ignore=lambda folder, names: [
        n for n in names if not n.endswith(".obt") and not os.path.isdir(os.path.join(folder, n))])
    for folder, _, files in os.walk(target):
        for f in files:
            path = os.path.join(folder, f)
            with open(path, encoding="utf-8") as file:
                text = file.read()
            style = os.path.relpath(os.path.join(site, "css/site.css"), folder)
            with open(path[:-4] + ".html", "w", encoding="utf-8") as page:
                page.write(view_obt.page(view_obt.lines_of(text, True), f, True, style, view_obt.links_of(path, text, True)))


class Formalised:
    def __init__(self, site):
        """Rows whose page is not on the site are reported and get no label."""
        self.rows = {}
        for document, system, where, what in table("formalised"):
            if system not in TITLE:
                raise SystemExit(f"formalised.tsv: no such system: {system}")
            if os.path.exists(os.path.join(site, where)):
                self.rows.setdefault(document, []).append((system, where, what))
            else:
                print(f"formalised: {document}: not on the site: {where}")

    @staticmethod
    def label(system, where, what):
        return (f'<a href="../{where}" title="{TITLE[system]}: {html.escape(what)}">'
                f"[.{system}]</a>")

    def labels(self, document):
        """One label for each system, to stand after a link; relative to a page one folder below the root."""
        first = {}
        for row in self.rows.get(document, []):
            first.setdefault(row[0], row)
        return "".join(" " + self.label(*row) for row in first.values())

    def details(self, document):
        """What is formalised, one line for each row."""
        rows = self.rows.get(document, [])
        if not rows:
            return ""
        items = "".join(f"<li>{self.label(*row)} {html.escape(row[2])}</li>" for row in rows)
        return f"    <p>Formalised in part:</p>\n    <ul>{items}</ul>\n"
