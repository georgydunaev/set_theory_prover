#!/usr/bin/env python3
"""The outline of each system as one HTML file that works offline: SITE/<SYSTEM>/<SYSTEM>_outline.html ->
SITE/outlines/<SYSTEM>.html, and SITE/mathematics/outline.html -> SITE/outlines/Mathematics.html.

    python3 tools/outline_standalone.py SITE [SYSTEM...]

The file is the outline page with its style sheets and its scripts of the site written into it, and every other
relative link made absolute (https://obeliskproofassistant.github.io/...): saved anywhere, it looks as the page
does on the site, and its links to theorems, proofs and symbols lead to the site. This is the "html" download
of the outline ("[mktd3|obt|html|pdf]", program/shared/html/html_common.ML outline_formats). Run by
tools/publish_pdfs_detached.sh next to tools/outline_pdfs.py. Exit status 1 if a system did not build; the
others are written.

An outline that has parts on the site (tools/outline_parts.py) has them in its file too, compressed: the browser unpacks and shows the one that
the address names, by #part-3 or by the id of a row in it. #all-parts shows the whole outline, for a search in all of it.
A file that would be above LIMIT is written as several, outlines/<SYSTEM>.html, <SYSTEM>-2.html, ..., each with a range of the parts. The parts keep
their numbers, each file lists all of them, and a link to a row in another file leads to that file on the site. A row that a file does not have is
looked up in the next one, so the address of a row is <SYSTEM>.html#NAME here too.
"""
# [WHY] No page of the site is above 2 MB (goal 4 of the website), and those of the libraries grew with every theorem (21 MB, 2026-12-30). Packed, the
# download stays one file at its old address, and a phone builds the elements of one part only.
# [WHY] (2026-12-31) Packing alone does not hold that limit: the outline of functional analysis had 2.2 MB packed, nearly all of it in its 177 parts. So a
# larger download gets one file more, however long the outline becomes. The links between its files are absolute, as all others: a file that was
# saved alone finds the other files on the site.
# [WHY] (operator, 2026-12-20) the html download is the outline as "Save as" would keep it, named after the
# system (MKTD3.html): the page itself links ../css/ and ../js/, which a downloaded outline.html lost.
import base64
import collections
import gzip
import json
import os
import re
import sys
from pathlib import Path
from urllib.parse import urljoin

import outline_parts

SITE_URL = "https://obeliskproofassistant.github.io/"
MATHEMATICS = "Mathematics"
LIMIT = 2_000_000      # bytes of a file
STYLESHEET = re.compile(r'<link\b(?=[^>]*\brel="stylesheet")[^>]*\bhref="([^"]+)"[^>]*>')
SCRIPT = re.compile(r'<script\b[^>]*\bsrc="([^"]+)"[^>]*>\s*</script>')
IMPORT = re.compile(r'@import\s+url\(\s*"([^"]+)"\s*\)\s*;')
LINK = re.compile(r'\b(href|src)="([^"#][^"]*)"')
ABSOLUTE = re.compile(r"^[a-z][a-z0-9+.-]*:", re.I)


def source(site: Path, system: str) -> Path:
    if system == MATHEMATICS:
        return site / "mathematics" / "outline.html"
    return site / system / (system + "_outline.html")


def local(site: Path, page: str, href: str):
    """The file of the site that href on page names, or None for a link that leaves the site."""
    if ABSOLUTE.match(href) or href.startswith("//"):
        return None
    path = urljoin(page, href.split("#")[0].split("?")[0])
    return site / path


def style(site: Path, page: str, href: str) -> str:
    """The style sheet at href with the sheets it imports written in their place."""
    path = urljoin(page, href)
    text = (site / path).read_text(encoding="utf-8")
    return IMPORT.sub(lambda m: style(site, path, m[1]), text)


def absolute(page: str, html: str) -> str:
    """The links of the page as addresses of the site."""
    return LINK.sub(lambda m: m[0] if ABSOLUTE.match(m[2]) or m[2].startswith("//")
                    else f'{m[1]}="{urljoin(SITE_URL + page, m[2])}"', html)


def standalone(site: Path, page: str, html: str, script_type: str = "") -> str:
    html = STYLESHEET.sub(lambda m: m[0] if local(site, page, m[1]) is None
                          else "<style>\n" + style(site, page, m[1]) + "\n</style>", html)
    scripts = []

    def script(m):
        file = local(site, page, m[1])
        if file is None:
            return m[0]
        text = file.read_text(encoding="utf-8")
        if "</script" in text.lower():
            raise ValueError(f"{file} contains </script")
        scripts.append(f"<script{script_type}>\n" + text + "\n</script>")
        return ""
    # [WHY] the scripts of the site are loaded with defer: written at the end of the body they run, as then,
    # after the page is read.
    html = SCRIPT.sub(script, html)
    html = absolute(page, html)
    end = html.rfind("</body>")
    if end < 0:
        raise ValueError("no </body>")
    return html[:end] + "\n".join(scripts) + "\n" + html[end:]


# The text of a part is packed in three steps, and unpack below undoes them. The number of a bound variable becomes its distance from the one before it;
# each of the TAGS most costly tags becomes one character of the private area of Unicode, which no outline uses; then gzip and base64.
# [WHY] gzip alone finds only what repeats within 32 KB. With the first two steps the outline of differential geometry (42 MB on 31 December 2026) has
# 1.1 MB instead of 2.5 MB.
TAGS = 6000
PRIVATE = 0xE000
BINDING = re.compile(r'((id="|href="#)(?:term-)?binding-)(\d+)"')
ANY_TAG = re.compile(r"<[^>]+>")

# Shows a part. The scripts of the site wait as text (type "text/plain") until the outline stands on the page, because they work on its elements;
# a script that comes with the text of a page does not run by itself. Another part is shown by loading the file again, so they run once.
UNPACK = r"""const inflate = async base64 => {
  const bytes = Uint8Array.from(atob(base64), c => c.charCodeAt(0));
  return new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'))).text();
};
const unpack = async (base64, tags) => {
  let last = 0;
  return (await inflate(base64)).replace(/[\uE000-\uF8FF]/g, c => tags[c.charCodeAt(0) - 0xE000])
    .replace(/((id="|href="#)(?:term-)?binding-)(-?\d+)"/g, (_, start, kind, n) => `${start}${kind === 'id="' ? last += +n : last - n}"`);
};"""
READER = r"""<script data-reader>
(async () => {
""" + UNPACK + r"""
  const data = name => document.querySelector(`script[data-${name}]`).textContent;
  const packed = [...document.querySelectorAll('script[data-part]')].map(element => element.textContent);
  const note = document.getElementById('outline-note'), START = /<main><div class="outline"[^>]*>/, STOP = '</div></main>';
  const name = () => { try { return decodeURIComponent(location.hash.slice(1)); } catch { return ''; } };
  try {
    // the parts have numbers from 1 through all files; files: [address, number of its first part], here: this file
    const tags = (await inflate(data('tags'))).split('\n'), titles = JSON.parse(data('titles')), {files, here} = JSON.parse(data('files'));
    const first = files[here][1], last = first + packed.length - 1, whole = files.length === 1;
    const part = n => unpack(packed[n - first], tags);
    const address = n => (n >= first && n <= last ? '' : files.findLast(file => file[1] <= n)[0]) + '#part-' + n;
    // the part that the address names: its number, 0 for all parts of this file, or null if another file has it, which is opened then
    const wanted = async () => {
      const id = name(), number = /^part-(\d+)$/.exec(id);
      if (id === 'all-parts') return 0;
      if (number) {
        const n = Math.min(Math.max(number[1], 1), titles.length);
        if (n >= first && n <= last) return n;
        location.replace(address(n));
        return null;
      }
      for (let n = first; id && n <= last; n++) if ((await part(n)).includes(`id="${id}"`)) return n;
      if (!id || here + 1 === files.length) return first;
      location.replace(files[here + 1][0] + location.hash);
      return null;
    };
    const shown = await wanted();
    if (shown === null) return;
    const step = (n, text) => titles[n - 1] ? `<a href="${address(n)}">${text}</a>` : `<span>${text}</span>`;
    const list = titles.map((title, i) => `<li><a href="${address(i + 1)}"${i + 1 === shown ? ' aria-current="page"' : ''}>${title}</a></li>`).join('');
    const bar = `<nav class="outline-parts" aria-label="Parts of the outline">${shown ? step(shown - 1, 'Previous') : ''}<details><summary>` +
      (shown ? `${shown} of ${titles.length}: ${titles[shown - 1]}` : whole ? `All ${titles.length} parts` : `Parts ${first} to ${last} of ${titles.length}`) +
      `</summary><ol>${list}</ol></details>` +
      (shown ? step(shown + 1, 'Next') + `<a href="#all-parts">All parts${whole ? '' : ' of this file'}</a>` : '') + '</nav>';
    let body = await part(shown || first);
    if (!shown) {
      const bodies = [];
      for (let n = first; n <= last; n++) bodies.push((await part(n)).replace(/<!--part-->[^]*?<!--\/part-->/g, ''));
      const cut = text => [text.search(START) + text.match(START)[0].length, text.lastIndexOf(STOP)];
      const [start, stop] = cut(bodies[0]);
      body = bodies[0].slice(0, start) + bodies.map(text => text.slice(...cut(text))).join('') + bodies[0].slice(stop);
    } else {
      document.title += `, part ${shown} of ${titles.length}`;
    }
    note.outerHTML = body.replace('<main>', () => bar + '<main>');
    for (const waiting of document.querySelectorAll('body script:not([type]):not([data-reader]), script[type="text/plain"]')) {
      const script = document.createElement('script');
      script.textContent = waiting.textContent;
      waiting.replaceWith(script);
    }
    const go = () => document.getElementById(name())?.scrollIntoView();
    go();
    addEventListener('hashchange', async () => {
      if (document.getElementById(name())) return go();
      if (!name()) return;
      const n = await wanted();
      if (n !== null && n !== shown) location.reload();
    });
  } catch (error) {
    console.error(error);
    note.hidden = false;
  }
})();
</script>"""


def distances(text: str) -> str:
    """The text with the distance of each number of a bound variable from the number that was declared last."""
    last = 0

    def number(m):
        nonlocal last
        n = int(m[3])
        if m[2] == 'id="':
            last, distance = n, n - last
        else:
            distance = last - n
        return f'{m[1]}{distance}"'
    return BINDING.sub(number, text)


def packed(bodies: list) -> tuple:
    """(tags, bodies), each as base64 for unpack."""
    bodies = [distances(body) for body in bodies]
    if any(chr(PRIVATE) <= c <= "\uF8FF" for body in bodies for c in set(body)):
        raise ValueError("the outline has a character of the private area")
    count = collections.Counter(tag for body in bodies for tag in ANY_TAG.findall(body) if "\n" not in tag)
    tags = sorted((t for t in count if count[t] > 1), key=lambda t: (-count[t] * len(t), t))[:TAGS]
    code = {tag: chr(PRIVATE + i) for i, tag in enumerate(tags)}

    def small(text):
        return base64.b64encode(gzip.compress(text.encode("utf-8"), 9, mtime=0)).decode("ascii")
    return small("\n".join(tags)), [small(ANY_TAG.sub(lambda m: code.get(m[0], m[0]), body)) for body in bodies]


def file_name(system: str, number: int) -> str:
    return f"{system}.html" if number == 1 else f"{system}-{number}.html"


def ranges(sizes: list, room: float) -> list:
    """(first, end) of ranges of the parts, each as long as the sum of its sizes is at most room, or with one part."""
    starts, total = [0], 0
    for i, size in enumerate(sizes):
        if i > starts[-1] and total + size > room:
            starts.append(i)
            total = 0
        total += size
    return list(zip(starts, [*starts[1:], len(sizes)]))


def in_parts(site: Path, page: str, pages: list, system: str) -> list:
    """The files of an outline with these parts, the pages of the site: one, or as many as LIMIT needs."""
    titles = re.findall(r"<li><a [^>]*>(.*?)</a></li>", re.search(r'<nav class="outline-parts".*?</nav>', pages[0], re.S)[0])
    if len(titles) != len(pages):
        raise ValueError("the list of the parts does not have all parts")
    bodies = []
    for text in pages:
        text = re.sub(r'<nav class="outline-parts".*?</nav>', "", text, count=1, flags=re.S)
        text = re.sub(r'href="outline(?:-\d+)?\.html#', 'href="#', text)     # the address of a row is #ID, whatever its part
        bodies.append(absolute(page, text[re.search(r"<body[^>]*>", text).end():text.rindex("</body>")]))
    first = pages[0]
    head = outline_parts.ADDED.sub("", first[:re.search(r"<body[^>]*>", first).end()])
    head = outline_parts.TITLE.sub(r"\1\3", head, count=1)
    places, sizes, room = [(0, len(pages))], None, LIMIT
    while True:
        tags, small = zip(*(packed(part) for part in linked(bodies, places, system)))
        files = [[SITE_URL + "outlines/" + file_name(system, n), start + 1] for n, (start, _) in enumerate(places, 1)]
        texts = [one_file(site, page, head, titles, {"files": files, "here": n}, tags[n], small[n]) for n in range(len(places))]
        if len(places) == len(pages) or max(len(text.encode("utf-8")) for text in texts) <= LIMIT:
            return texts
        sizes = sizes or [len(body) for body in small[0]]
        room *= 0.9      # a file also has the style, the scripts, the titles and the tags
        places = ranges(sizes, room)


def linked(bodies: list, places: list, system: str) -> list:
    """The parts of each file. A link to a row of another file gets the address of that file."""
    ids = [{name for body in bodies[a:b] for name in outline_parts.ID.findall(body)} for a, b in places]

    def file_of(own, m):
        other = next((n for n, names in enumerate(ids, 1) if m[1] in names), None) if m[1] not in own else None
        return m[0] if other is None else f'href="{SITE_URL}outlines/{file_name(system, other)}#{m[1]}"'
    if len(places) == 1:
        return [bodies]
    return [[re.sub(r'\bhref="#([^"]+)"', lambda m, own=own: file_of(own, m), body) for body in bodies[a:b]] for (a, b), own in zip(places, ids)]


def one_file(site: Path, page: str, head: str, titles: list, files: dict, tags: str, bodies: list) -> str:
    """The file with these packed parts. titles: those of all parts; files: what READER knows of the files."""
    address = SITE_URL + re.sub(r"[^/]+_(outline\.html)$", r"\1", page)
    link = f'<a href="{address}">{address}</a>'

    def data(name, value):
        return f'<script type="application/json" data-{name}>{json.dumps(value, ensure_ascii=False).replace("<", chr(92) + "u003c")}</script>'
    scripts = [data("titles", titles), data("files", files),
               f'<script type="application/gzip" data-tags>{tags}</script>',
               *(f'<script type="application/gzip" data-part>{body}</script>' for body in bodies)]
    shell = standalone(site, page, f'{head}\n<p id="outline-note" hidden>This browser cannot unpack the outline. It is also at {link}.</p>\n'
                       f"<noscript><p>This file needs JavaScript. The outline is also at {link}.</p></noscript>\n" + "\n".join(scripts) +
                       "\n</body></html>\n", ' type="text/plain"')
    end = shell.rindex("</body>")
    return shell[:end] + READER + "\n" + shell[end:]


def build(site: Path, system: str) -> bool:
    page = source(site, system).relative_to(site).as_posix()
    try:
        pages = [path.read_text(encoding="utf-8") for path in
                 ([site / page] if system == MATHEMATICS else outline_parts.files(site, system))]
        texts = in_parts(site, page, pages, system) if len(pages) > 1 else [standalone(site, page, pages[0])]
        folder = site / "outlines"
        folder.mkdir(exist_ok=True)
        targets = [folder / file_name(system, n) for n in range(1, len(texts) + 1)]
        for target, text in zip(targets, texts):
            tmp = target.with_name(target.name + ".tmp")
            tmp.write_text(text, encoding="utf-8")
            os.replace(tmp, target)
        for old in folder.glob(f"{system}-*.html"):      # of an outline that had more files
            if old not in targets and re.fullmatch(r"-\d+\.html", old.name.removeprefix(system)):
                old.unlink()
    except (OSError, ValueError) as exc:
        sys.stderr.write(f"outline_standalone: {system} failed: {exc}\n")
        return False
    for target in targets:
        size = target.stat().st_size
        print(f"outline_standalone: {target}" + (f" has {size:,} bytes, more than the 2 MB that a page may have" if size > LIMIT else ""))
    return True


def main() -> int:
    if len(sys.argv) < 2:
        sys.stderr.write(__doc__)
        return 2
    site = Path(sys.argv[1])
    systems = sys.argv[2:] or sorted(p.parent.name for p in site.glob("*/*_outline.html")
                                     if p.name == p.parent.name + "_outline.html") + \
        ([MATHEMATICS] if source(site, MATHEMATICS).exists() else [])
    failed = [s for s in systems if not build(site, s)]
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
