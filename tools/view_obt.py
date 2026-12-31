#!/usr/bin/env python3
"""Show a theory file (.obt) with line numbers, colours and symbols, in the terminal or as an HTML page.

  ./obelisk view FILE.obt                    # terminal
  ./obelisk view FILE.obt --html PAGE.html   # one page that needs no other file, unless --style HREF links a stylesheet
  (the pages of the site come from write_pages, which cuts a long file into parts)
  options: --ascii (no symbols), --word NAME (this name without its symbol), --no-numbers, --color always|never

[WHY] An .obt file is plain text. Line numbers, colours and symbols are not in
it; they belong to the viewer. On a page every name links to its declaration. The viewer reads words only: it checks nothing (./obelisk compile
does) and knows no type: a name is coloured as a type when the file has a formation rule for it.
"""
import argparse
import bisect
import functools
import html
import itertools
import os
import re
import sys
import unicodedata

# A string is one piece: the \n in it is no Greek letter.
TOKEN = re.compile(r'(?P<comment>#[^\n]*)|(?P<string>"(?:[^"\\\n]|\\.)*")' r"|(?P<word>(?!\\Scaling(?![A-Za-z]))\\[A-Za-z]+(?:_(?:\{\w+\}|\w))?|[A-Za-z]_\{\w+\}|[A-Za-z_][\w']*)|(?P<num>\d+)"
                   r"|(?P<mark>\\Scaling|\|-|:=|->|=>|=COMP=|≠|/=|<=|[():;.*|<=+/-])|(?P<space>\s+)|(?P<other>.)")
SECTIONS = ("Formation", "Introduction", "Elimination", "Computation", "Uniqueness")
# the first word of a block, and its colour; an abbreviation of a proof is proved as a theorem
BLOCK_WORDS = {"Type": "keyword", "Const": "keyword", "Schema": "theorem", "Thm": "theorem", "Axm": "axiom",
               "Example": "theorem", "Counterexample": "theorem",
               "abbrevType": "keyword", "abbrevFm": "keyword", "abbrevTerm": "keyword", "abbrevPrf": "theorem",
               "discouraged": "comment", "checked": "comment",
               "Section": "keyword", "Notation": "keyword", "let": "keyword", "open": "keyword", "End": "keyword"}
# local notation (tools/theory_notation.py): words that are names in a block without `calc` or `where`
PROOF_WORDS = {"calc", "by", "sym", "at", "where", "and"}
STEP_WORDS = {"proof", "take", "assume", "have", "obtain", "let", "show", "with", "qed"}        # names in a block without `proof` and `qed`
SYMBOLS = {"Forall": "∀", "Exists": "∃", "Pi": "Π", "And": "∧", "Sigma": "Σ", "fn": "λ", "->": "→", "=>": "⇒", "|-": "⊢", "*": "×", ":=": "≔", "=COMP=": "≡",
           "<=": "≤", "/=": "≠", "\\Scaling": "⋅"}

# role -> (colour, bold); the colours of the outlines on the site (css/obelisk_pages.css, .ol-*)
STYLE = {
    "comment": ("#73c097", False),
    "keyword": ("#60a5fa", True),
    "theorem": ("#4ade80", True),
    "axiom": ("#f87171", True),
    "name": ("#ffffff", True),
    "type": ("#f0abfc", False),
    "bound": ("#f2d794", False),
    "number": ("#fde68a", False),
    "mark": ("#9ca3af", False),
}
TEXT, PAPER, LINE_NUMBER = "#e5e7eb", "#0b0f19", "#6b7280"


def read_tokens(text):
    """[kind, text, role] for every piece of the text; the pieces joined are the text."""
    tokens = [[m.lastgroup, m.group(), None] for m in TOKEN.finditer(text)]
    code = [t for t in tokens if t[0] not in ("space", "comment")]
    at = lambda i: code[i][1] if 0 <= i < len(code) else ""
    types, start, section = set(), 0, None
    blocks = []          # (tokens of one block)
    for i, (kind, word, _) in enumerate(code):
        first = i == start
        if first and word in BLOCK_WORDS:
            code[i][2] = BLOCK_WORDS[word]
            # let x + y := ..., let - x := ..., let |x| := ... and let (c : A) \Scaling (x : B) := ... declare a sign, no name
            sign = word == "let" and (at(i + 1) in ("-", "|", "(") or i + 2 < len(code) and code[i + 2][0] == "mark" and at(i + 2) != ":=")
            if i + 1 < len(code) and word not in ("Section", "open", "End") and not sign:
                code[i + 1][2] = "name"
            if word in ("Example", "Counterexample") and at(i + 2) == "of":
                code[i + 2][2] = "keyword"
            section = None
        elif word in SECTIONS and at(start) in ("Type", "Const"):
            code[i][2], section = "keyword", word
        elif word == "End" and at(start) in ("Type", "Const") and at(i + 1) == ";":
            code[i][2] = "keyword"
        # the symbol of a formation rule: first after the heading, after ; or after |-
        if section == "Formation" and at(i - 1) in ("Formation", ";", "|-"):
            j = i + 1 if word == "(" else i
            # ( x : A ) is a premise, not the form of a type
            if at(j + 1) != ":" or word != "(":
                if j < len(code) and code[j][0] == "word" and not (word == "(" and is_premise(code, i)):
                    types.add(code[j][1])
        if word == ";" and (at(start) == "use" or (at(start) in BLOCK_WORDS and at(start) not in ("Type", "Const")) or at(i - 1) == "End"):
            blocks.append(code[start:i + 1])
            start = i + 1
    blocks.append(code[start:])
    parameters = [set()]     # of the open sections, the innermost last
    for block in blocks:
        first = block[0][1] if block else ""
        bound = {block[i][1] for i in range(len(block) - 1) if block[i][0] == "word" and block[i][2] is None and block[i + 1][1] == "."}
        if {"proof", "qed"} <= {t[1] for t in block}:      # the names of the steps
            bound |= {block[i][1] for i in range(1, len(block) - 1) if block[i][0] == "word" and (
                block[i - 1][1] in ("assume", "have", "obtain", "let") or block[i - 1][1] in ("where", "and") and block[i + 1][1] == ":")}
        for i in range(len(block)):
            if is_premise(block, i):
                i += 1
                while block[i][0] == "word":
                    bound.add(block[i][1])
                    i += 1
        if first == "let":
            bound |= {t[1] for t in itertools.takewhile(lambda t: t[1] != ":=", block) if t[0] == "word" and t[2] is None}
        if first in ("Section", "Notation"):
            parameters.append(parameters[-1] | bound)
        elif first == "End" and len(parameters) > 1:
            parameters.pop()
        bound |= parameters[-1]
        words = {t[1] for t in block}
        for i, token in enumerate(block):
            if token[2] is None and token[1] in PROOF_WORDS and {"calc", "where", "qed"} & words and (token[1] == "calc" or block[i - 1][1] != "("):
                token[2] = "keyword"
        for i, token in enumerate(block):
            if token[2] is None and token[1] in STEP_WORDS and {"proof", "qed"} <= words and block[i - 1][1] != "(":
                token[2] = "keyword"
        for token in block:
            if token[2] is None:
                kind, word, _ = token
                token[2] = ("bound" if word in bound else "type" if word in types else
                            "number" if kind == "num" else "mark" if kind == "mark" else None)
    for token in tokens:
        if token[0] == "comment":
            token[2] = "comment"
    return tokens


def is_premise(code, i):
    """( NAME : ..., ( NAME NAME ... : ... or ( NAME ( x : A ) ... : ..., with i at the first parenthesis"""
    word = lambda k: code[k][1] if k < len(code) else ""
    if word(i) != "(" or i + 1 >= len(code) or code[i + 1][0] != "word":
        return False
    k = i + 2
    while k < len(code) and code[k][0] == "word":
        k += 1
    while word(k) == "(":
        depth = 0
        while k < len(code):
            depth += {"(": 1, ")": -1}.get(word(k), 0)
            k += 1
            if depth == 0:
                break
    return word(k) == ":"


USE = re.compile(r'\s*use\s+"([^"\n]+\.obt)"\s*;')


@functools.lru_cache(maxsize=None)
def declarations(text):
    """name -> line where it is declared: the blocks, and the symbols that the rules of a Type or Const block give.
    A name of a let stands as "let NAME", because it holds in its section only.
    [WHY] Remembered, because the pages of many files link to the names of the same used file; the caller changes nothing in it."""
    places, line, code = {}, 1, []
    for kind, word, role in read_tokens(text):
        if kind not in ("space", "comment"):
            code.append((kind, word, role, line))
        line += word.count("\n")
    start, rules = 0, False      # of the rule; whether a rule of a Type or Const block is read
    for i, (kind, word, role, line) in enumerate(code):
        if role == "name":
            places.setdefault("let " + word if code[i - 1][1] == "let" else word, line)
            rules = code[i - 1][1] in ("Type", "Const")
        if role == "keyword" and word in SECTIONS:
            start = i + 1
        elif word == ";" and rules:
            rule = code[start:i]
            turnstile = next((k for k, t in enumerate(rule) if t[1] == "|-"), -1)
            head = [t for t in rule[turnstile + 1:turnstile + 3] if t[1] != "("][:1]
            if head and head[0][0] in ("word", "num") and head[0][2] not in ("bound", "keyword", "name"):
                places.setdefault(head[0][1], head[0][3])
            start = i + 1
    return places


def links_of(path, text, others):
    """name -> address of its declaration; with others, also in the files that this one uses, whose pages stand
    beside them. The address of a line is #L and its number."""
    links, seen = {}, set()

    def visit(path, text, page):
        for name, line in declarations(text).items():
            links.setdefault(name, f"{page}#L{line}")
        for line in text.split("\n") if others else ():
            m = USE.match(line)
            used = m and os.path.normpath(os.path.join(os.path.dirname(path), m[1]))
            if used and used not in seen and os.path.isfile(used):
                seen.add(used)
                address = os.path.relpath(used, top)[:-4] + ".html"
                links[os.path.relpath(used, top)] = address
                with open(used, encoding="utf-8") as f:
                    visit(used, f.read(), address)
    top = os.path.dirname(os.path.abspath(path))
    visit(os.path.abspath(path), text, "")
    return links


def shown_name(name):
    r"""A name like \Gamma_1 as plain in program/shared/libs/display_name.ML shows it: with the Greek letter."""
    letter = re.match(r"\\([A-Za-z]+)", name)
    if not letter:
        return name
    # Unicode calls lambda "lamda"
    word = letter[1].lower().replace("lambda", "lamda")
    size = "CAPITAL" if letter[1][0].isupper() else "SMALL"
    return unicodedata.lookup(f"GREEK {size} LETTER {word.upper()}") + name[letter.end():]


def lines_of(text, symbols, words=()):
    """The lines of the file, each a list of (text, role). The names in words are shown without their symbol."""
    lines = [[]]
    for kind, word, role in read_tokens(text):
        shown = SYMBOLS.get(word, word) if symbols and word not in words and kind in ("word", "mark") and role not in ("name", "bound") else word
        shown = shown_name(shown) if symbols and kind == "word" else shown
        for i, part in enumerate(shown.split("\n")):
            if i:
                lines.append([])
            if part:
                lines[-1].append((part, role))
    return lines[:-1] if not lines[-1] else lines


def terminal(lines, color, numbers):
    def paint(text, hexcolor, bold=False):
        if not color:
            return text
        r, g, b = (int(hexcolor[i:i + 2], 16) for i in (1, 3, 5))
        return f"\033[{'1;' if bold else ''}38;2;{r};{g};{b}m{text}\033[0m"
    width = len(str(len(lines)))
    out = []
    for n, line in enumerate(lines, 1):
        number = paint(f"{n:>{width}}  ", LINE_NUMBER) if numbers else ""
        # a control character in the file must not reach the terminal
        safe = lambda s: "".join(c if c.isprintable() or c == "\t" else "\ufffd" for c in s)
        out.append(number + "".join(paint(safe(t), *STYLE[role]) if role else safe(t) for t, role in line))
    return "\n".join(out) + "\n"


def rows_of(lines, numbers, links):
    """The lines as HTML, each an element with the id L and its number."""
    words = {symbol: word for word, symbol in SYMBOLS.items()}
    open_blocks = []         # the words Section, Notation, Type and Const whose End is still to come

    def piece(text, role, n):
        if role == "keyword" and text in ("Section", "Notation", "Type", "Const"):
            open_blocks.append(text)
        elif role == "keyword" and text == "End" and open_blocks:
            open_blocks.pop()
        shown = f'<span class="{role}">{html.escape(text)}</span>' if role else html.escape(text)
        address = None if role in ("name", "bound", "comment", "keyword") else (
            open_blocks[:1] in (["Section"], ["Notation"]) and links.get("let " + text)) or links.get(text) or links.get(words.get(text))
        return f'<a href="{html.escape(address)}">{shown}</a>' if address and address != f"#L{n}" else shown

    def body_of(line, n):
        whole = "".join(t for t, _ in line)
        used = USE.match(whole)
        address = used and links.get(os.path.normpath(used[1]))
        if address:
            a, b = used.span(1)
            return f'{html.escape(whole[:a])}<a href="{html.escape(address)}">{html.escape(whole[a:b])}</a>{html.escape(whole[b:])}'
        return "".join(piece(t, role, n) for t, role in line)
    rows = []
    for n, line in enumerate(lines, 1):
        number = f'<a class="line" href="#L{n}" data-n="{n}"></a>' if numbers else ""
        rows.append(f'<span id="L{n}">{number}{body_of(line, n)}</span>')
    return rows


def page(lines, title, numbers, stylesheet=None, links=None, above=""):
    """The whole file as one page. above: HTML between the title and the text."""
    return document(title, title, rows_of(lines, numbers, links or {}), len(lines), stylesheet, above)


def document(tab, title, rows, count, stylesheet, above, script="", style=""):
    """A page with these rows of a file of count lines."""
    style = style + "\n".join(f".{role} {{ color: {c};{' font-weight: 700;' if bold else ''} }}" for role, (c, bold) in STYLE.items())
    width = len(str(count))
    body = "\n".join(rows)
    link = f'<link rel="stylesheet" href="{html.escape(stylesheet)}">\n' if stylesheet else ""
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(tab)}</title>
{link}<style>
body {{ margin: 0; padding: 1.5rem; background: {PAPER}; color: {TEXT}; }}
h1 {{ font: 600 1.1rem system-ui, sans-serif; margin: 0 0 1rem; }}
pre {{ margin: 0; overflow-x: auto; font: .9rem/1.5 ui-monospace, "DejaVu Sans Mono", Menlo, Consolas, monospace; }}
/* the number is drawn by the style, so copied text does not contain it */
.line::before {{ content: attr(data-n); display: inline-block; width: {width}ch; margin-right: 2ch; text-align: right; }}
.line {{ color: {LINE_NUMBER}; text-decoration: none; }}
:target {{ background: #1e293b; }}
pre a {{ color: inherit; text-decoration: none; }}
pre a:hover {{ text-decoration: underline; }}
{style}
</style>
{script}</head>
<body>
<h1>{html.escape(title)}</h1>
{above}<pre>{body}</pre>
</body>
</html>
"""


# [WHY] A page above 2 MB loads slowly on a phone (goal 4 of the website). A big outline has parts for the same reason (tools/outline_parts.py);
# here they are larger, because a reader searches in a file more than in an outline, and the browser searches one part.
PART_LIMIT = 1_000_000   # characters of a part, about
PARTS_STYLE = """.parts { position: sticky; top: 0; display: flex; gap: 1rem; align-items: baseline; margin: 0 0 1rem; padding: .6rem 0; background: #0b0f19; font: .9rem system-ui, sans-serif; }
html { scroll-padding-top: 3.5rem; }
.parts a { color: #bae6fd; }
.parts > span { color: #94a3b8; }
.parts details { flex: 1; min-width: 0; text-align: center; }
.parts summary { cursor: pointer; }
.parts ol { max-height: 60vh; overflow-y: auto; margin: .5rem 0 0; text-align: left; }
.parts a[aria-current] { color: #ffffff; font-weight: 700; text-decoration: none; }
"""


def block_starts(source):
    """The numbers of the lines where a block begins, with the comment above it: places to cut a page. No block, so no
    proof, is cut: js/formula_display.js of the site reads the lines of a proof from one page."""
    found, before = [], ""      # before: the last line that is neither empty nor a comment
    for i, line in enumerate(source):
        if line.strip() and before.endswith(";") and not source[i - 1].startswith("#"):
            head = next((l for l in source[i:] if l.strip() and not l.startswith("#")), "")
            word = re.match(r"\w*", head)[0]
            if word in BLOCK_WORDS and word != "End":
                found.append(i + 1)
        if line.strip() and not line.startswith("#"):
            before = re.sub(r"\s*#.*", "", line).rstrip()
    return found


def part_starts(source, rows):
    """The number of the first line of each part."""
    sums = list(itertools.accumulate((len(row) + 1 for row in rows), initial=0))     # sums[i]: the characters before line i + 1
    count, places, starts = -(-sums[-1] // PART_LIMIT), block_starts(source) if sums[-1] > PART_LIMIT else [], [1]
    for k in range(1, count):
        place = min((p for p in places if p > starts[-1]), default=None, key=lambda p: abs(sums[p - 1] - k * sums[-1] / count))
        if place:
            starts.append(place)
    return starts


def pages(text, name, stylesheet, links, above=""):
    """[(file, HTML)] for the theory file name.obt: name.html, and for a long one its other parts name-2.html, name-3.html, ... Other pages link
    a line as name.html#L123, whatever its part, because the parts move when the file grows: a script of the first part opens the right one."""
    title, lines = name + ".obt", lines_of(text, True)
    rows = rows_of(lines, True, links)
    source = text.split("\n")
    starts = part_starts(source, rows)
    if len(starts) == 1:
        return [(name + ".html", document(title, title, rows, len(lines), stylesheet, above))]
    files = [f"{name}{f'-{n}' if n > 1 else ''}.html" for n in range(1, len(starts) + 1)]
    ends = [s - 1 for s in starts[1:]] + [len(lines)]
    part_of = lambda line: bisect.bisect_right(starts, line) - 1
    names = sorted((line, declared) for declared, line in declarations(text).items() if not declared.startswith("let "))

    def label(n):
        first = next((declared for line, declared in names if starts[n] <= line <= ends[n]), "")
        return f"lines {starts[n]} to {ends[n]}" + (f", from {html.escape(first)}" if first else "")

    def bar(n):
        step = lambda i, word, rel: f'<a rel="{rel}" href="{files[i]}">{word}</a>' if 0 <= i < len(files) else f"<span>{word}</span>"
        items = "".join(f'<li><a href="{file}"{" aria-current=" + chr(34) + "page" + chr(34) if i == n else ""}>{label(i)}</a></li>' for i, file in enumerate(files))
        return (f'<nav class="parts" aria-label="Parts of the file">{step(n - 1, "Previous", "prev")}<details><summary>{n + 1} of {len(files)}: '
                f'{label(n)}</summary><ol>{items}</ol></details>{step(n + 1, "Next", "next")}</nav>\n')
    finder = ('<script id="line-parts" type="application/json">' + str(starts) + "</script>\n<script>\n(() => {\n"
              "  const starts = JSON.parse(document.getElementById('line-parts').textContent);\n"
              "  const open = () => {\n    const line = /^#L(\\d+)$/.exec(location.hash), n = line ? starts.filter(s => s <= line[1]).length : 1;\n"
              f"    if (n > 1) location.replace('{name}-' + n + '.html' + location.hash);\n  }};\n"
              "  open();\n  addEventListener('hashchange', open);\n})();\n</script>\n")
    result = []
    for n, (file, start, end) in enumerate(zip(files, starts, ends)):
        def link(m):
            other = part_of(int(m[1]))
            return m[0] if other == n else f'href="{files[other]}#L{m[1]}"'
        here = [re.sub(r'href="#L(\d+)"', link, row) for row in rows[start - 1:end]]
        result.append((file, document(f"{title}, part {n + 1} of {len(files)}", title, here, len(lines), stylesheet,
                                      bar(n) + (above if n == 0 else ""), finder if n == 0 else "", PARTS_STYLE)))
    return result


def write_pages(path, text, stylesheet, above=""):
    """The pages of the theory file path beside it."""
    folder, name = os.path.split(path)
    for file, content in pages(text, name[:-4], stylesheet, links_of(path, text, True), above):
        with open(os.path.join(folder, file), "w", encoding="utf-8") as f:
            f.write(content)


def fragments(text, directory):
    """Thm_NAME.html: the proof of a theorem (Thm or Schema) as written, with the symbols of SYMBOLS. The pages of the systems with
    a theory file show it; the rules are entries of their own (program/obt/site/type_declarations.ML)."""
    os.makedirs(directory, exist_ok=True)
    source, coloured = text.split("\n"), lines_of(text, False)
    symbol = lambda t, role: SYMBOLS.get(t, t) if role not in ("name", "bound", "comment") else shown_name(t) if role == "bound" else t
    for m in re.finditer(r"^(?:Thm|Schema|Example|Counterexample) +(\S+)\s.*?:=\s*(.*?)\s*;[ \t]*$", text, re.S | re.M):
        start, end = m.span(2)
        first, last = text.count("\n", 0, start), text.count("\n", 0, end)
        # the parts of the line with := that follow it; other lines are whole
        column, lines = start - (text.rfind("\n", 0, start) + 1), []
        for n in range(first, last + 1):
            at, kept = 0, []
            stop = end - (text.rfind("\n", 0, end) + 1) if n == last else len(source[n])
            for t, role in coloured[n]:
                a, b = max(at, column if n == first else 0), min(at + len(t), stop)
                if a < b:
                    piece = html.escape(symbol(t[a - at:b - at], role))
                    kept.append(f'<span class="{role}">{piece}</span>' if role else piece)
                at += len(t)
            lines.append("".join(kept))
        with open(os.path.join(directory, f"Thm_{m[1]}.html"), "w", encoding="utf-8") as f:
            f.write(dedent(lines, column) + "\n")


def dedent(lines, column):
    """The lines after the first without the margin that puts them under the first."""
    blank = lambda s: len(s) - len(s.lstrip(" "))
    margin = min([column] + [max(blank(l) - 2, 0) for l in lines[1:] if l.strip()])
    return "\n".join(lines[:1] + [l[margin:] for l in lines[1:]])


def main(argv=None):
    parser = argparse.ArgumentParser(prog="obelisk view", description="Show a theory file (.obt) with colours.")
    parser.add_argument("file")
    parser.add_argument("--html", metavar="PAGE", help="write an HTML page instead")
    parser.add_argument("--style", metavar="HREF", help="with --html: link this stylesheet (the pages of the site link css/site.css)")
    parser.add_argument("--fragments", metavar="DIRECTORY", help="write the proofs as parts of HTML pages")
    parser.add_argument("--ascii", action="store_true", help="show Pi, fn, -> as they are written")
    parser.add_argument("--word", metavar="NAME", action="append", default=[], help="show this name without its symbol: --word And")
    parser.add_argument("--no-numbers", action="store_true", help="no line numbers")
    parser.add_argument("--color", choices=("auto", "always", "never"), default="auto")
    args = parser.parse_args(argv)
    if not args.file.endswith(".obt"):
        print(f"obelisk view: {args.file} is not an .obt file", file=sys.stderr)
        return 2
    try:
        with open(args.file, encoding="utf-8") as f:
            text = f.read()
        if args.fragments:
            fragments(text, args.fragments)
            return 0
        lines = lines_of(text, not args.ascii, args.word)
        if args.html:
            if os.path.exists(args.html) and os.path.samefile(args.html, args.file):
                print("obelisk view: the page would overwrite the file", file=sys.stderr)
                return 2
            with open(args.html, "w", encoding="utf-8") as f:
                f.write(page(lines, os.path.basename(args.file), not args.no_numbers, args.style,
                             links_of(args.file, text, bool(args.style))))
            print(f"wrote {args.html}")
        else:
            color = args.color == "always" or (
                args.color == "auto" and sys.stdout.isatty() and not os.environ.get("NO_COLOR"))
            sys.stdout.write(terminal(lines, color, not args.no_numbers))
            sys.stdout.flush()
    except BrokenPipeError:
        os.dup2(os.open(os.devnull, os.O_WRONLY), sys.stdout.fileno())
    except (OSError, UnicodeDecodeError) as error:
        print(f"obelisk view: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
