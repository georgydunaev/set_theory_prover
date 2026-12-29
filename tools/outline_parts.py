#!/usr/bin/env python3
"""A big outline of the site as several pages, its parts: <SYSTEM>/<SYSTEM>_outline.html, <SYSTEM>_outline-2.html, ...

    python3 tools/outline_parts.py SITE [SYSTEM...]     # split the published outlines again, e.g. after a change of LIMIT

split(page, system) gives the pages, one for an outline that is not big. joined(pages) is the page that was split, character
for character; published(site, system) reads it from the site. tools/publish_pages.py splits, and stops if the joined page is
another one. The downloads and the checks need the whole outline and read published(...).

What split adds stands between the comments MARK and END, but for three things that joined takes back: the title of the tab
says which part it is, a link to a row of another part names its page, and a closed section that is the whole content of a
part is open.
"""
# [WHY] (operator, 2026-12-29) decision mktd1/outline-parts: a browser needs long for 92,000 elements.
import json
import os
import re
import sys
from pathlib import Path

LIMIT = 600_000   # characters of a part
SMALL = 100_000   # a shorter part joins the one beside it
MARK, END = "<!--part-->", "<!--/part-->"
ADDED = re.compile(re.escape(MARK) + ".*?" + re.escape(END), re.S)
START = re.compile(r'<main><div class="outline"[^>]*>')
STOP = "</div></main>"
TAG = re.compile(r"<(/?)([a-z][a-z0-9]*)\b[^>]*>")
VOID = {"br", "hr", "img", "wbr"}
SUMMARY = re.compile(r'<summary class="ol-head">(.*?)</summary>', re.S)
CLOSED = '<details class="ol-sec">'
OPENED = '<details class="ol-sec" open data-closed>'
TITLE = re.compile(r"(<title>[^<]*?), part \d+ of (\d+)(</title>)")
ID = re.compile(r'\bid="([^"]+)"')


class Node:
    """An element of the outline: a section with its children, or anything else (a row, a comment), which is never cut."""
    def __init__(self, start, tag):
        self.start, self.end, self.tag = start, None, tag
        self.section = 'class="ol-sec"' in tag
        self.row = False      # a numbered row
        self.children, self.title = [], ""


def nodes(text):
    """The elements at the top of the outline."""
    top = Node(0, "")
    top.section = True
    path, inside = [top], 0     # inside: open elements inside one that is never cut
    for m in TAG.finditer(text):
        closing, name = m[1], m[2]
        if name in VOID:
            continue
        if inside:
            inside += -1 if closing else 1
            if not inside:
                path.pop().end = m.end()
        elif closing:
            path.pop().end = m.end()
        else:
            node = Node(m.start(), m[0])
            path[-1].children.append(node)
            path.append(node)
            if node.section:
                node.title = SUMMARY.match(text, m.end())[1]
            else:
                node.row = text.startswith('<span class="ol-num">', m.end())
                inside = 1
    if path != [top]:
        raise ValueError("the elements of the outline are not closed")
    return top.children


def places(section, depth=1):
    """(place, depth) where a section can be cut: before a child, but not between a heading or a comment and what follows it."""
    for before, child in zip([None] + section.children, section.children):
        if before and (before.section or before.row):
            yield child.start, depth
        if child.section:
            yield from places(child, depth + 1)


def cuts(text, top):
    """The places where a part ends and the next one begins."""
    sections = [n for n in top if n.section]
    starts = [0] + [n.start for n in sections[1:]] + [len(text)]     # the first section has the comments before it too
    chunks = []
    for node, start, end in zip(sections, starts, starts[1:]):
        count = -(-(end - start) // LIMIT)
        piece, last = (end - start) / count, start
        for i in range(1, count):
            # a place between subsections is better than one between rows, if it is not far away
            place = min((p for p in places(node) if p[0] > last), default=None,
                        key=lambda p: abs(p[0] - start - i * piece) + 0.15 * piece * (p[1] - 1))
            if place:
                chunks.append((last, place[0]))
                last = place[0]
        chunks.append((last, end))
    parts = []
    for start, end in chunks:
        if parts and end - parts[-1][0] <= LIMIT:
            parts[-1][1] = end
        else:
            parts.append([start, end])
    i = 0
    while len(parts) > 1 and i < len(parts):
        if parts[i][1] - parts[i][0] >= SMALL:
            i += 1
            continue
        beside = [j for j in (i - 1, i + 1) if 0 <= j < len(parts)]
        j = min(beside, key=lambda j: parts[j][1] - parts[j][0])
        a, b = sorted((i, j))
        parts[a:b + 1] = [[parts[a][0], parts[b][1]]]
        i = 0
    return [start for start, _ in parts[1:]]


def file_name(system, number, stored=False):
    """The page of a part: its address on the site, or the file that holds it."""
    return (system + "_" if stored else "") + ("outline.html" if number == 1 else f"outline-{number}.html")


def added(html):
    return MARK + html + END


def plain(title):
    """The title of a section without the number of its rows, its structure and the file of the rules."""
    return re.sub(r" \(\d+\)(   \w.*)?$|, as written in \S+$", "", title, flags=re.S)


def names(top, bounds):
    """The name of each part: its first and its last section."""
    whole = [(n, plain(n.title), [i for i, (a, b) in enumerate(bounds) if a < n.end and b > n.start]) for n in top if n.section]
    result = []
    for i in range(len(bounds)):
        here = [title + (f" ({parts.index(i) + 1} of {len(parts)})" if len(parts) > 1 else "")
                for _, title, parts in whole if i in parts]
        result.append(here[0] if len(here) == 1 else f"{here[0]} – {here[-1]}")
    return result


def bar(titles, number):
    """The navigation: previous, number and name, next. The name opens the list of all parts."""
    def step(i, text, rel):
        return (f'<a rel="{rel}" href="{file_name("", i)}">{text}</a>' if 1 <= i <= len(titles) else f"<span>{text}</span>")
    items = "".join(f'<li><a href="{file_name("", i)}"' + (' aria-current="page"' if i == number else "") + f">{title}</a></li>"
                    for i, title in enumerate(titles, 1))
    return ('<nav class="outline-parts" aria-label="Parts of the outline">' + step(number - 1, "Previous", "prev") +
            f"<details><summary>{number} of {len(titles)}: {titles[number - 1]}</summary><ol>{items}</ol></details>" +
            step(number + 1, "Next", "next") + "</nav>")


def finder(rows):
    """The script of the first part. Pages of the site link a row as outline.html#NAME, whatever its part: it opens the part."""
    data = json.dumps({n: " ".join(ids) for n, ids in rows.items()}, ensure_ascii=False, separators=(",", ":"))
    return ('<script id="outline-rows" type="application/json">' + data.replace("<", "\\u003c") + "</script><script>"
            "(() => { const rows = JSON.parse(document.getElementById('outline-rows').textContent), "
            "name = decodeURIComponent(location.hash.slice(1)); "
            "for (const n in rows) if (name && rows[n].split(' ').includes(name)) "
            "location.replace('outline-' + n + '.html' + location.hash); })();</script>")


def split(page, system):
    """The pages of the outline: [page] if it is not big."""
    start = START.search(page)
    if len(page) <= LIMIT or not start:
        return [page]
    stop = page.rindex(STOP)
    head, text, tail = page[:start.end()], page[start.end():stop], page[stop:]
    top = nodes(text)
    edges = [0, *cuts(text, top), len(text)]
    bounds = list(zip(edges, edges[1:]))
    if len(bounds) == 1:
        return [page]
    titles = names(top, bounds)
    part_of = {}
    for number, (a, b) in enumerate(bounds, 1):
        for m in ID.finditer(text, a, b):
            part_of[m[1]] = number

    def around(place):
        """The sections that a cut at place goes through, the outermost first."""
        found, level = [], top
        while True:
            node = next((n for n in level if n.section and n.start < place < n.end), None)
            if node is None:
                return found
            found.append(node)
            level = node.children

    pages = []
    for number, (a, b) in enumerate(bounds, 1):
        def link(m):
            other = part_of.get(m[1], number)
            return m[0] if other == number else f'href="{file_name(system, other)}#{m[1]}"'
        body = text[a:b]
        alone = [n for n in top if n.section and a < n.end and b > n.start]
        if len(alone) == 1 and alone[0].tag == CLOSED and alone[0].start >= a:
            at = alone[0].start - a
            body = body[:at] + OPENED + body[at + len(CLOSED):]
        body = re.sub(r'href="#([^"]+)"', link, body)
        before = "".join(f'<details class="ol-sec" open><summary class="ol-head">{n.title} (continued)</summary>' for n in around(a))
        after = "</details>" * len(around(b))
        first = head.replace("</title>", f", part {number} of {len(bounds)}</title>", 1)
        if number == 1:
            rows = {}
            for name, n in part_of.items():
                if n > 1 and "binding-" not in name:     # a bound variable is linked from its own row only
                    rows.setdefault(n, []).append(name)
            first = first.replace("</head>", added(finder(rows)) + "</head>", 1)
        first = first.replace("<main>", added(bar(titles, number)) + "<main>", 1)
        pages.append(first + (added(before) if before else "") + body + (added(after) if after else "") + tail)
    return pages


def joined(pages):
    """The page that split was given."""
    if len(pages) == 1:
        return pages[0]
    bodies = []
    for page in pages:
        page = TITLE.sub(r"\1\3", ADDED.sub("", page), count=1)
        start, stop = START.search(page).end(), page.rindex(STOP)
        body = re.sub(r'href="outline(?:-\d+)?\.html#', 'href="#', page[start:stop]).replace(OPENED, CLOSED)
        bodies.append(body)
        if len(bodies) == 1:
            head, tail = page[:start], page[stop:]
    return head + "".join(bodies) + tail


def checked_split(page, system):
    """split, or an error if the parts do not give the page back."""
    pages = split(page, system)
    if joined(pages) != page:
        raise ValueError(f"the parts of the outline of {system} do not give the outline back")
    return pages


def files(site, system):
    """The files of the parts of a published outline."""
    first = Path(site) / system / file_name(system, 1, stored=True)
    found = TITLE.search(first.read_text(encoding="utf-8")[:5000])
    return [first.with_name(file_name(system, n, stored=True)) for n in range(1, int(found[2]) + 1 if found else 2)]


def published(site, system):
    """The whole outline of a system of the site."""
    return joined([path.read_text(encoding="utf-8") for path in files(site, system)])


def write(site, system, pages):
    """Writes the parts of an outline to the site, each with its short name, and removes the parts that are gone."""
    folder = Path(site) / system
    folder.mkdir(exist_ok=True)
    kept = {folder / file_name(system, number, stored=True): page for number, page in enumerate(pages, 1)}
    for path, page in kept.items():
        path.write_text(page, encoding="utf-8")
        short = path.with_name(path.name.removeprefix(system + "_"))
        if not short.is_symlink():
            os.symlink(path.name, short)
    for path in set(folder.glob(f"{system}_outline*.html")) - set(kept):
        path.with_name(path.name.removeprefix(system + "_")).unlink(missing_ok=True)
        path.unlink()


def main():
    if len(sys.argv) < 2:
        sys.stderr.write(__doc__)
        return 2
    site = Path(sys.argv[1])
    for system in sys.argv[2:] or sorted(p.parent.name for p in site.glob("*/*_outline.html") if p.name == p.parent.name + "_outline.html"):
        pages = checked_split(published(site, system), system)
        write(site, system, pages)
        print(f"{system}: {len(pages)} part{'s' * (len(pages) > 1)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
