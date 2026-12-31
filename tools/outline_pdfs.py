#!/usr/bin/env python3
"""The outline of each system as a PDF: SITE/<SYSTEM>/<SYSTEM>_outline.html -> SITE/outlines/<SYSTEM>.pdf.

    python3 tools/outline_pdfs.py SITE [SYSTEM...]

The PDF has the text and the colours of the outline page. A link of the page to another place of the page is
a link inside the PDF. The only links that lead out of the PDF are those to an address https://..., the sources
named in the comment at the beginning; a link to another page of the site is none. The proofs that generated/<SYSTEM>.obt contains
(a system with a theory file) stand in place of "(...)". The bookmarks are the sections and the entries. Run by tools/publish_pdfs_detached.sh when an
outline, a style file or this tool changed. Exit status 1 if a system did not build; the others are written.
"""
# [WHY] (operator, 2026-12-19) the PDF is as colourful and as clickable as the page, with links inside the PDF:
# so its source is the page, and its colours are read from the css/ of the site, where they are defined.
# [WHY] reportlab and the DejaVu TrueType fonts: LuaLaTeX cannot load fonts in this container,
# and pdflatex would need a LaTeX name for every glyph. A glyph no font here has (the
# mathematical alphanumerics, U+1D400 onwards) is drawn as its base letter in a style of its own:
# script capitals oblique, bold letters bold.
import os
import re
import sys
import tempfile
import unicodedata
import zlib
from html.parser import HTMLParser
from pathlib import Path

from reportlab import rl_config
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4, landscape
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

import outline_parts
import view_obt

FONT_DIR = Path("/usr/share/fonts/truetype/dejavu")
FONTS = {"mono": "DejaVuSansMono.ttf", "monobold": "DejaVuSansMono-Bold.ttf", "sans": "DejaVuSans.ttf",
         "script": "DejaVuSansMono-Oblique.ttf", "bold": "DejaVuSans-Bold.ttf"}
SIZE = 7.5
LEADING = 9.5
MARGIN = 28.0
COLUMNS = 170          # characters in a line before it wraps
WRAP_INDENT = 2        # more than the indent of the wrapped line
STYLES = ("obelisk_pages.css", "formula_display.css")     # in the order in which the page loads them
NUMBERS = re.compile(r'<div class="outline" style="--numbers: (\d+)ch">')     # the column of the numbers at the left edge
WORD = re.compile(r"[A-Za-z_][\w']+")
PACKED = 500           # objects in one compressed stream; a reader unpacks a whole stream to get one of them


# ---- the colours: the part of CSS that the two files use for the outlines

def split(text: str, separators: str) -> list:
    """The parts of text between separators that stand outside brackets."""
    parts, depth = [""], 0
    for c in text:
        depth += (c in "([") - (c in ")]")
        if depth == 0 and c in separators:
            parts.append("")
        else:
            parts[-1] += c
    return [p.strip() for p in parts if p.strip()]


PIECE = re.compile(r"\.(?P<cls>[\w-]+)|#(?P<id>[\w-]+)|\[(?P<attr>[\w-]+)(?:(?P<op>[$^*]?=)\"(?P<value>[^\"]*)\")?\]"
                   r"|:is\((?P<any>.*)\)|(?P<tag>[a-z][\w-]*|\*)")


def compound(text: str):
    """The tests of one compound selector, or None for a selector about states or parts (:hover, ::before)."""
    tests, at = [], 0
    while at < len(text):
        m = PIECE.match(text, at)
        if not m:
            return None
        if m["any"] is not None:
            choices = [compound(c) for c in split(m["any"], ",")]
            if None in choices:
                return None
            tests.append(("any", choices))
        else:
            tests.append(m.groupdict())
        at = m.end()
    return tests


def weight(tests: list) -> int:
    return sum(max(map(weight, t[1])) if isinstance(t, tuple) else 10000 if t["id"] else 0 if t["tag"] == "*" else
               1 if t["tag"] else 100 for t in tests)


def matches(tests: list, tag: str, attrs: dict) -> bool:
    for t in tests:
        if isinstance(t, tuple):
            ok = any(matches(c, tag, attrs) for c in t[1])
        elif t["cls"]:
            ok = t["cls"] in attrs.get("class", "").split()
        elif t["id"]:
            ok = attrs.get("id") == t["id"]
        elif t["attr"]:
            have, want = attrs.get(t["attr"]), t["value"]
            ok = have is not None and (want is None or {"=": have == want, "$=": have.endswith(want),
                                                        "^=": have.startswith(want), "*=": want in have}[t["op"]])
        else:
            ok = t["tag"] in ("*", tag)
        if not ok:
            return False
    return True


def tested(rules: list) -> list:
    """The attributes on which the rules depend."""
    found = set()

    def look(tests):
        for t in tests:
            if isinstance(t, tuple):
                for choice in t[1]:
                    look(choice)
            else:
                found.update(["class"] * bool(t["cls"]) + ["id"] * bool(t["id"]) + [t["attr"]] * bool(t["attr"]))
    for chain, *_ in rules:
        for tests in chain:
            look(tests)
    return sorted(found)


def read_styles(folder: Path) -> list:
    """(tests of the selector, custom property or color or font-weight, value), weakest first."""
    rules = []
    for file in STYLES:
        text = re.sub(r"/\*.*?\*/", "", (folder / file).read_text(encoding="utf-8"), flags=re.S)
        text = re.sub(r"@[^{};]*\{(?:[^{}]*\{[^{}]*\})*[^{}]*\}", "", text)
        for selectors, body in re.findall(r"([^{}]+)\{([^{}]*)\}", text):
            wanted = []
            for declaration in body.split(";"):
                name, _, value = (s.strip() for s in declaration.partition(":"))
                if name in ("color", "font-weight") or name.startswith("--"):
                    if "color-mix" not in value:          # the declaration before it is the colour for readers without it
                        wanted.append((name, value))
            for selector in split(selectors, ",") if wanted else []:
                chain = [compound(c) for c in split(selector.replace(":root", "html"), " >\n")]
                if None not in chain:
                    for name, value in wanted:
                        strong = value.endswith("!important")
                        rules.append(((strong, sum(map(weight, chain)), len(rules)), chain, name,
                                      value.replace("!important", "").strip()))
    return [r[1:] for r in sorted(rules, key=lambda r: r[0])]


def colour(value: str, variables: dict):
    """#rrggbb, or None for a value that is inherited."""
    while value.startswith("var("):
        name, _, other = value[4:-1].partition(",")
        value = variables.get(name.strip(), other.strip())
    if re.fullmatch(r"#[0-9a-fA-F]{3}", value):
        value = "#" + "".join(2 * c for c in value[1:])
    return value if re.fullmatch(r"#[0-9a-fA-F]{6}", value) else None


# ---- the page as lines of characters

class Outline(HTMLParser):
    """lines: each a list of [character, colour, bold, target]; places: id -> line; marks: (line, depth, title)."""

    def __init__(self, rules: list, proofs: dict, numbers: int = 0):
        super().__init__()
        self.rules, self.proofs = rules, proofs
        self.tested, self.known = tested(rules), {}     # known: an element and those around it -> what the rules say
        self.stack = []          # (tag, attributes, colour, bold, variables, target)
        self.lines, self.places, self.marks, self.margin = [[]], {}, [], numbers
        self.newline()
        self.reading = False
        self.entry = None        # the id of the entry that is being read
        self.fraction = 0
        self.plain = []          # (line, first, last column, word) that may name an entry

    def classes(self) -> list:
        return [c for _, attrs, *_ in self.stack for c in attrs.get("class", "").split()]

    def newline(self, always: bool = False):
        if always or len(self.lines[-1]) > self.margin:
            self.lines.append([])
        self.lines[-1][:] = [[" ", None, False, None]] * self.margin

    def write(self, text: str, target=None):
        _, _, shade, bold, _, inherited = self.stack[-1]
        for i, part in enumerate(text.expandtabs(4).split("\n")):
            if i:
                self.newline(True)
            at = len(self.lines[-1])
            self.lines[-1] += [[c, shade, bold, target or inherited] for c in part]
            if not (target or inherited):
                self.plain += [(len(self.lines) - 1, at + m.start(), at + m.end(), m[0], self.stack[-1][1].get("class", ""),
                                "obt" in self.classes()) for m in WORD.finditer(part)]

    def style(self, tag: str, attrs: dict) -> dict:
        # [WHY] (2026-12-31) the same few kinds of links are repeated 1.4 million times in one outline, and to try all rules
        # for each of them took more than half of the time.
        key = tuple((t, *map(a.get, self.tested)) for t, a in [*(s[:2] for s in self.stack), (tag, attrs)])
        found = self.known.get(key)
        if found is None:
            found = {}
            for chain, name, value in self.rules:
                if matches(chain[-1], tag, attrs):
                    above = iter(reversed(self.stack))
                    if all(any(matches(c, t, a) for t, a, *_ in above) for c in reversed(chain[:-1])):
                        found[name] = value
            if len(self.known) > 100_000:
                self.known.clear()
            self.known[key] = found
        return found

    def handle_starttag(self, tag, attrs):
        if tag in ("link", "meta", "br", "hr", "img", "input"):
            return
        attrs = {k: v or "" for k, v in attrs}
        _, _, shade, bold, variables, target = self.stack[-1] if self.stack else (None, {}, "#e5e5e5", False, {}, None)
        found = self.style(tag, attrs)
        variables = {**variables, **{k: v for k, v in found.items() if k.startswith("--")}}
        shade = colour(found.get("color", ""), variables) or shade
        if "font-weight" in found:
            bold = found["font-weight"] in ("600", "700", "800", "bold")
        href = attrs.get("href", "")
        if href.startswith("#"):
            target = href[1:]
        elif href.startswith("https://"):
            target = href
        self.stack.append((tag, attrs, shade, bold, variables, target))
        if tag == "main":
            self.reading = True
        if not self.reading:
            return
        names = attrs.get("class", "").split()
        if tag == "details":
            self.newline()
        elif tag in ("summary", "div"):
            self.newline()
            if tag == "summary":
                self.newline(True)
                self.marks.append([len(self.lines) - 1, sum(t == "details" for t, *_ in self.stack) - 1, ""])
        elif "infer-num" in names:
            self.fraction = len(self.lines[-1])
        elif "infer-bar" in names or "infer-den" in names:
            width = len(self.lines[-1]) - self.fraction
            self.newline(True)
            self.lines[-1] = [[" ", None, False, None]] * self.fraction
            if "infer-bar" in names:
                self.write("─" * width)
        if "id" in attrs:
            self.places.setdefault(attrs["id"], len(self.lines) - 1)
            if "binding-" not in attrs["id"]:
                self.entry = attrs["id"]
        if "ol-name" in names:
            self.marks.append([len(self.lines) - 1, sum(t == "details" for t, *_ in self.stack), ""])

    def handle_endtag(self, tag):
        if not any(t == tag for t, *_ in self.stack):
            return
        while self.stack.pop()[0] != tag:
            pass
        if tag == "main":
            self.reading = False
        if self.reading and tag in ("summary", "div", "details"):
            self.newline()

    def handle_data(self, text):
        if not self.reading:
            return
        here = self.classes()
        if "ol-num" in here:       # in its column, left of the rows
            _, _, shade, bold, _, target = self.stack[-1]
            self.lines[-1][:len(text.strip())] = [[c, shade, bold, target] for c in text.strip()]
            return
        if "ol-proof" in here:
            # "Proof. (...) QED.": the proof, where the theory file has it
            proof = self.proofs.get(self.entry)
            if proof is not None and "ol-dots" in here:
                margin = len(self.lines[-1]) * " "
                self.feed_part('<span class="obt">' + proof.replace("\n", "\n" + margin) + "</span>")
            elif proof is not None:
                self.write(text)
            return
        if self.stack[-1][0] == "summary" or "ol-name" in self.stack[-1][1].get("class", "").split():
            self.marks[-1][2] += text
        if "obt" in here and self.stack[-1][1].get("class") == "name":
            self.places.setdefault(text, len(self.lines) - 1)
        self.write(text)

    def feed_part(self, text: str):
        part = Outline(self.rules, {})
        part.known = self.known
        part.stack, part.reading, part.lines, part.margin = [(t, {**a, "class": a.get("class", "").replace("ol-proof", "")}, "#e5e5e5",
            False, v, None) for t, a, _, _, v, _ in self.stack if t != "a"], True, self.lines, 0
        part.places, part.plain = self.places, self.plain
        part.feed(text)
        part.close()

    def link_words(self):
        """A word that is the name of an entry links to it, where the page has no links of its own:
        in the text of a theory file, and everywhere if no word of the page is linked."""
        linked = any(c[3] and not c[3].startswith("https://") for line in self.lines for c in line)
        for n, first, last, word, kind, theory in self.plain:
            if word in self.places and (theory or not linked) and kind not in ("bound", "name", "keyword") \
                    and (kind not in ("comment", "ol-comment") or "_" in word) \
                    and "ol-name" not in kind and "ol-kind" not in kind and "ol-head" not in kind and self.places[word] != n:
                for c in self.lines[n][first:last]:
                    c[3] = word


# ---- the PDF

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


def glyph(faces: dict, c: str, bold: bool) -> tuple:
    """(font name, text, the advance is that of a column) that draws c"""
    for role in ("monobold", "mono", "sans") if bold else ("mono", "sans"):
        name, cmap = faces[role]
        if ord(c) in cmap:
            return name, c, role != "sans"
    base = unicodedata.normalize("NFKC", c)
    style = "script" if "SCRIPT" in unicodedata.name(c, "") else "bold"
    name, cmap = faces[style]
    if base and all(ord(b) in cmap for b in base):
        return name, base, False
    raise ValueError(f"no font for U+{ord(c):04X}")


def wrap(line: list, numbers: int = 0) -> list:
    """The line in rows of at most COLUMNS, broken at a space if there is one in the last third."""
    indent = next((i for i, c in enumerate(line) if i >= numbers and c[0] != " "), 0)
    indent = min(indent + WRAP_INDENT, COLUMNS // 2)
    rows = []
    while len(line) > COLUMNS:
        cut = next((i for i in range(COLUMNS, COLUMNS * 2 // 3, -1) if line[i][0] == " "), COLUMNS)
        rows.append(line[:cut])
        rest = line[cut:]
        while rest and rest[0][0] == " ":
            rest = rest[1:]
        line = [[" ", None, False, None]] * indent + rest
    return rows + [line]


def runs(row: list, faces: dict):
    """(column, font, text, colour) of the pieces of a row that are drawn at once."""
    piece = None
    for x, (c, shade, bold, _) in enumerate(row):
        if c == " ":
            if piece:
                piece[2] += c
            continue
        font, text, steady = glyph(faces, c, bold)
        if piece and steady and piece[4] and (piece[1], piece[3]) == (font, shade):
            piece[2] += text
        else:
            if piece:
                yield piece[:4]
            piece = [x, font, text, shade, steady]
        if not steady:
            yield piece[:4]
            piece = None
    if piece:
        yield piece[:4]


def links(row: list):
    """(first column, column after the last, target)"""
    first = 0
    for x in range(1, len(row) + 1):
        if x == len(row) or row[x][3] != row[first][3]:
            if row and row[first][3]:
                yield first, x, row[first][3]
            first = x


def pack(data: bytes) -> bytes:
    """The same PDF with every object that is no stream (links, pages, bookmarks) in compressed streams, as PDF 1.5 allows."""
    # [WHY] (2026-12-31) every link is an object of 180 bytes that reportlab writes as plain text, with 20 bytes for its place.
    # The 634,000 links of FunctionalAnalysis were 127 of 143 MB, more than GitHub takes; packed they are 9 MB.
    table = int(data[data.rindex(b"startxref") + 9:].split(None, 1)[0])
    lines = data[table:].split(b"\n")                      # xref, "0 count", then a line for each object, the first for number 0
    count = int(lines[1].split()[1])
    offsets = [int(line[:10]) for line in lines[3:2 + count]] + [table]
    out = [b"%PDF-1.5" + data[8:offsets[0]]]
    size, places, loose = len(out[0]), {}, []              # places: number -> (kind, offset or number of the stream, 0 or index in it)

    def add(number: int, text: bytes):
        nonlocal size
        places[number] = (1, size, 0)
        out.append(b"%d 0 obj\n" % number + text + b"\nendobj\n")
        size += len(out[-1])

    def stream(number: int, entries: bytes, content: bytes):
        packed = zlib.compress(content, 9)
        add(number, b"<< " + entries + b" /Filter /FlateDecode /Length %d >>\nstream\n" % len(packed) + packed + b"\nendstream")

    for number, (start, end) in enumerate(zip(offsets, offsets[1:]), 1):
        text = data[data.index(b"obj\n", start) + 4:data.rindex(b"endobj", start, end)].rstrip(b"\n")
        if text.endswith(b"endstream"):
            add(number, text)
        else:
            loose.append((number, text))
    for first in range(0, len(loose), PACKED):
        part, at, head = loose[first:first + PACKED], 0, []
        for index, (number, text) in enumerate(part):
            places[number] = (2, count, index)
            head.append(b"%d %d" % (number, at))
            at += len(text) + 1
        numbers = b" ".join(head) + b"\n"
        stream(count, b"/Type /ObjStm /N %d /First %d" % (len(part), len(numbers)), numbers + b"\n".join(text for _, text in part))
        count += 1
    # the table of the places, each row as its difference to the row above (predictor 12), which compresses well
    places[0], places[count] = (0, 0, 65535), (1, size, 0)
    rows, above = [], bytes(7)
    for number in range(count + 1):
        kind, where, index = places[number]
        row = bytes([kind]) + where.to_bytes(4, "big") + index.to_bytes(2, "big")
        rows.append(b"\2" + bytes((a - b) & 255 for a, b in zip(row, above)))
        above = row
    trailer = data[data.index(b"trailer", table):]
    kept = [re.search(rb"/%s\s+\d+ 0 R" % key, trailer)[0] for key in (b"Root", b"Info")]
    kept += re.findall(rb"/ID\s*\[\s*<\w+>\s*<\w+>\s*\]", trailer)
    begin = size
    stream(count, b"/Type /XRef /Size %d /W [1 4 2] /DecodeParms << /Predictor 12 /Columns 7 >> " % (count + 1) + b" ".join(kept),
           b"".join(rows))
    return b"".join(out) + b"startxref\n%d\n%%%%EOF\n" % begin


def build(site: Path, system: str, faces: dict, rules: list) -> bool:
    try:
        proofs = {}
        theory_file = site / "generated" / (system + ".obt")
        if theory_file.exists():
            with tempfile.TemporaryDirectory() as folder:
                view_obt.fragments(theory_file.read_text(encoding="utf-8"), folder)
                for path in Path(folder).glob("Thm_*.html"):
                    proofs[path.stem[4:]] = path.read_text(encoding="utf-8").rstrip("\n")
        page = outline_parts.published(site, system)
        # [WHY] a statement of 47,000 characters would fill ten pages; the folded ones keep their first line (tools/library_outlines.py)
        page = re.sub(r'<details class="ol-long"><summary[^>]*>(.*?)</summary>.*?</details>', r"\1\n", page, flags=re.S)
        target = site / "outlines" / (system + ".pdf")
        numbers = int(NUMBERS.search(page)[1]) if 'class="ol-num"' in page else 0
        outline = Outline(rules, proofs, numbers)
        outline.feed(page)
        outline.close()
        outline.link_words()
        rows, start = [], []           # start: the first row of a line
        for line in outline.lines:
            while line and line[-1][0] == " ":
                line.pop()
            start.append(len(rows))
            if line or (rows and rows[-1]):
                rows += wrap(line, numbers)
        page_w, page_h = landscape(A4)
        advance = pdfmetrics.stringWidth("M", faces["mono"][0], SIZE)
        per_page = int((page_h - 2 * MARGIN) // LEADING)
        used = {c[3] for row in rows for c in row if c[3]} & set(outline.places)
        places, marks = {}, {}
        for name in used:
            places.setdefault(min(start[outline.places[name]], len(rows) - 1), []).append(name)
        for line, depth, title in outline.marks:
            marks.setdefault(min(start[line], len(rows) - 1), []).append((depth, title))
        target.parent.mkdir(exist_ok=True)
        tmp = target.with_name(target.name + ".tmp")
        rl_config.useA85 = 0           # the drawings as bytes, not as text that is a quarter longer
        pdf = canvas.Canvas(str(tmp), pagesize=(page_w, page_h), pageCompression=1)
        pdf.setTitle(system + " outline")
        pdf.setAuthor("Obelisk (generated from " + system + "_outline.html)")
        pdf.showOutline()
        level = -1
        for first in range(0, max(len(rows), 1), per_page):
            pdf.setFillColor(HexColor("#000000"))
            pdf.rect(0, 0, page_w, page_h, stroke=0, fill=1)
            for n, row in enumerate(rows[first:first + per_page], first):
                y = page_h - MARGIN - (n - first) * LEADING
                for name in places.get(n, []):
                    pdf.bookmarkHorizontal("to-" + name, 0, y + LEADING)
                for k, (depth, title) in enumerate(marks.get(n, [])):
                    level = min(depth, level + 1)
                    pdf.bookmarkHorizontal(f"mark-{n}-{k}", 0, y + LEADING)
                    pdf.addOutlineEntry(title, f"mark-{n}-{k}", level, closed=True)
                for x, font, text, shade in runs(row, faces):
                    pdf.setFont(font, SIZE)
                    pdf.setFillColor(HexColor(shade))
                    pdf.drawString(MARGIN + x * advance, y, text)
                for a, b, name in links(row):
                    box = [round(v, 1) for v in (MARGIN + a * advance, y - 2, MARGIN + b * advance, y + SIZE - 0.5)]
                    if name in used:
                        pdf.linkRect("", "to-" + name, box, relative=0, thickness=0)
                    elif name.startswith("https://"):
                        pdf.linkURL(name, box, relative=0, thickness=0)
            pdf.setFont(faces["mono"][0], SIZE)
            pdf.setFillColor(HexColor("#9ca3af"))
            pdf.drawRightString(page_w - MARGIN, MARGIN / 2, f"{system} outline, page {first // per_page + 1}")
            pdf.showPage()
        tmp.write_bytes(pack(pdf.getpdfdata()))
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
    faces, rules = register(), read_styles(site / "css")
    systems = sys.argv[2:] or sorted(p.parent.name for p in site.glob("*/*_outline.html") if p.name == p.parent.name + "_outline.html")
    failed = [s for s in systems if not build(site, s, faces, rules)]
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
