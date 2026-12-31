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
"""
# [WHY] No page of the site is above 2 MB (goal 4 of the website), and those of the libraries grew with every theorem (21 MB, 2026-12-30). Packed, that
# outline has less than 1 MB, stays one file at its old address, and a phone builds the elements of one part only.
# [WHY] (operator, 2026-12-20) the html download is the outline as "Save as" would keep it, named after the
# system (MKTD3.html): the page itself links ../css/ and ../js/, which a downloaded outline.html lost.
import base64
import gzip
import html as html_text
import os
import re
import sys
from pathlib import Path
from urllib.parse import urljoin

import outline_parts

SITE_URL = "https://obeliskproofassistant.github.io/"
MATHEMATICS = "Mathematics"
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


# Shows a part. The scripts of the site wait as text (type "text/plain") until the outline stands on the page, because they work on its elements;
# a script that comes with the text of a page does not run by itself. Another part is shown by loading the file again, so they run once.
READER = """<script>
(async () => {
  const packed = [...document.querySelectorAll('script[type="application/gzip"]')], note = document.getElementById('outline-note');
  const unpack = async element => {
    const bytes = Uint8Array.from(atob(element.textContent), c => c.charCodeAt(0));
    return new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'))).text();
  };
  const name = () => { try { return decodeURIComponent(location.hash.slice(1)); } catch { return ''; } };
  // the part that the address names: its number from 1, or 0 for all parts
  const wanted = async () => {
    const id = name(), number = /^part-(\\d+)$/.exec(id);
    if (id === 'all-parts') return 0;
    if (number) return Math.min(Math.max(number[1], 1), packed.length);
    for (let i = 0; id && i < packed.length; i++) if ((await unpack(packed[i])).includes(`id="${id}"`)) return i + 1;
    return 1;
  };
  try {
    const shown = await wanted();
    let body = await unpack(packed[shown ? shown - 1 : 0]);
    if (!shown) {
      const cut = text => [text.search(START) + text.match(START)[0].length, text.lastIndexOf(STOP)];
      const added = /<!--part-->[^]*?<!--\\/part-->/g, START = /<main><div class="outline"[^>]*>/, STOP = '</div></main>';
      const parts = [];
      for (const element of packed) parts.push((await unpack(element)).replace(added, ''));
      const [start, stop] = cut(parts[0]);
      body = parts[0].slice(0, start) + parts.map(text => text.slice(...cut(text))).join('') + parts[0].slice(stop);
      body = body.replace('<main>', '<nav class="outline-parts"><a href="#part-1">Show one part at a time</a></nav><main>');
    } else {
      document.title += `, part ${shown} of ${packed.length}`;
    }
    note.outerHTML = body;
    for (const waiting of document.querySelectorAll('body script:not([type]):not([data-reader]), script[type="text/plain"]')) {
      const script = document.createElement('script');
      script.textContent = waiting.textContent;
      waiting.replaceWith(script);
    }
    const go = () => document.getElementById(name())?.scrollIntoView();
    go();
    addEventListener('hashchange', async () => {
      if (document.getElementById(name())) return go();
      if (name() && await wanted() !== shown) location.reload();
    });
  } catch (error) {
    console.error(error);
    note.hidden = false;
  }
})();
</script>"""


def in_parts(site: Path, page: str, pages: list) -> str:
    """The file of an outline with these parts, the pages of the site."""
    bodies = []
    for text in pages:
        # the address of a row is #ID, whatever its part, and a part is #part-N
        text = re.sub(r'href="outline(?:-\d+)?\.html#', 'href="#', text)
        text = re.sub(r'href="outline(?:-(\d+))?\.html"', lambda m: f'href="#part-{m[1] or 1}"', text)
        text = text.replace("</nav>" + outline_parts.END, '<a href="#all-parts">All parts</a></nav>' + outline_parts.END, 1)
        start = re.search(r"<body[^>]*>", text)
        bodies.append(absolute(page, text[start.end():text.rindex("</body>")]))
    first = pages[0]
    head = first[:re.search(r"<body[^>]*>", first).end()]
    head = outline_parts.TITLE.sub(r"\1\3", outline_parts.ADDED.sub("", head), count=1)
    address = html_text.escape(urljoin(SITE_URL, re.sub(r"[^/]+_(outline\.html)$", r"\1", page)))
    packed = "\n".join('<script type="application/gzip">' + base64.b64encode(gzip.compress(body.encode("utf-8"), 9, mtime=0)).decode("ascii") + "</script>"
                       for body in bodies)
    note = (f'<p id="outline-note" hidden>This browser cannot unpack the outline. It is also at <a href="{address}">{address}</a>.</p>\n'
            f'<noscript><p>This file needs JavaScript. The outline is also at <a href="{address}">{address}</a>.</p></noscript>\n')
    shell = standalone(site, page, head + note + packed + "\n</body></html>\n", ' type="text/plain"')
    end = shell.rindex("</body>")
    return shell[:end] + READER.replace("<script>", "<script data-reader>", 1) + "\n" + shell[end:]


def build(site: Path, system: str) -> bool:
    page = source(site, system).relative_to(site).as_posix()
    try:
        pages = [path.read_text(encoding="utf-8") for path in
                 ([site / page] if system == MATHEMATICS else outline_parts.files(site, system))]
        text = in_parts(site, page, pages) if len(pages) > 1 else standalone(site, page, pages[0])
        target = site / "outlines" / (system + ".html")
        target.parent.mkdir(exist_ok=True)
        tmp = target.with_name(target.name + ".tmp")
        tmp.write_text(text, encoding="utf-8")
        os.replace(tmp, target)
    except (OSError, ValueError) as exc:
        sys.stderr.write(f"outline_standalone: {system} failed: {exc}\n")
        return False
    print(f"outline_standalone: {target}")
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
