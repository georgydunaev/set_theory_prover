#!/usr/bin/env python3
"""The outline of each system as a PDF: SITE/generated/<SYSTEM>.obt -> SITE/outlines/<SYSTEM>.pdf.

    python3 tools/outline_pdfs.py SITE [SYSTEM...]

Typesets the theory file as it is: monospace, long lines wrapped with an indent. The outline
pages link it as "pdf" next to nbg, obt and html. Run by tools/publish_pdfs_detached.sh when an
.obt changed. Exit status 1 if a system did not build; the others are written.
"""
# [WHY] (operator, 2026-12-18) the outlines are downloadable in several formats; the PDF is the
# .obt file typeset, so it says nothing the .obt does not.
# [WHY] reportlab and the DejaVu TrueType fonts: LuaLaTeX cannot load fonts in this container,
# and pdflatex would need a LaTeX name for every glyph. A glyph no font here has (the
# mathematical alphanumerics, U+1D400 onwards) is drawn as its base letter in a style of its own:
# script capitals oblique, bold letters bold.
import os
import sys
import unicodedata
from pathlib import Path

from reportlab.lib.pagesizes import A4, landscape
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

FONT_DIR = Path("/usr/share/fonts/truetype/dejavu")
FONTS = {"mono": "DejaVuSansMono.ttf", "sans": "DejaVuSans.ttf",
         "script": "DejaVuSansMono-Oblique.ttf", "bold": "DejaVuSans-Bold.ttf"}
SIZE = 7.5
LEADING = 9.0
MARGIN = 28.0
COLUMNS = 150          # characters in a line before it wraps
WRAP_INDENT = 6


def register() -> dict:
    faces = {}
    for role, file in FONTS.items():
        path = FONT_DIR / file
        if not path.is_file():
            raise SystemExit(f"outline_pdfs: missing font {path}")
        name = "Outline-" + role
        font = TTFont(name, str(path))
        pdfmetrics.registerFont(font)
        faces[role] = (name, font.face.charToGlyph)
    return faces


def glyph(faces: dict, c: str) -> tuple:
    """(font name, text) that draws c"""
    for role in ("mono", "sans"):
        name, cmap = faces[role]
        if ord(c) in cmap:
            return name, c
    base = unicodedata.normalize("NFKC", c)
    style = "script" if "SCRIPT" in unicodedata.name(c, "") else "bold"
    name, cmap = faces[style]
    if base and all(ord(b) in cmap for b in base):
        return name, base
    raise ValueError(f"no font for U+{ord(c):04X}")


def wrap(line: str) -> list:
    if len(line) <= COLUMNS:
        return [line]
    parts = [line[:COLUMNS]]
    rest = line[COLUMNS:]
    width = COLUMNS - WRAP_INDENT
    while rest:
        parts.append(" " * WRAP_INDENT + rest[:width])
        rest = rest[width:]
    return parts


def build(site: Path, system: str, faces: dict) -> bool:
    source = site / "generated" / (system + ".obt")
    target = site / "outlines" / (system + ".pdf")
    try:
        lines = source.read_text(encoding="utf-8").splitlines()
        target.parent.mkdir(exist_ok=True)
        tmp = target.with_name(target.name + ".tmp")
        page_w, page_h = landscape(A4)
        pdf = canvas.Canvas(str(tmp), pagesize=(page_w, page_h), pageCompression=1)
        pdf.setTitle(system + " outline")
        pdf.setAuthor("Obelisk (generated from " + system + ".obt)")
        advance = pdfmetrics.stringWidth("M", faces["mono"][0], SIZE)
        rows = [r for l in lines for r in wrap(l.expandtabs(4))]
        per_page = int((page_h - 2 * MARGIN) // LEADING)
        for start in range(0, max(len(rows), 1), per_page):
            y = page_h - MARGIN
            for row in rows[start:start + per_page]:
                x = MARGIN
                for c in row:
                    if c != " ":
                        name, text = glyph(faces, c)
                        pdf.setFont(name, SIZE)
                        pdf.drawString(x, y, text)
                    x += advance
                y -= LEADING
            pdf.setFont(faces["mono"][0], SIZE)
            pdf.drawRightString(page_w - MARGIN, MARGIN / 2, f"{system} outline, page {start // per_page + 1}")
            pdf.showPage()
        pdf.save()
        os.replace(tmp, target)
    except (OSError, ValueError) as exc:
        sys.stderr.write(f"outline_pdfs: {system} failed: {exc}\n")
        return False
    print(f"outline_pdfs: {target}")
    return True


def main() -> int:
    if len(sys.argv) < 2:
        sys.stderr.write(__doc__)
        return 2
    site = Path(sys.argv[1])
    faces = register()
    systems = sys.argv[2:] or sorted(p.stem for p in (site / "generated").glob("*.obt"))
    failed = [s for s in systems if not build(site, s, faces)]
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
