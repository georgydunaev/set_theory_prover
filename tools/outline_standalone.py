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
"""
# [WHY] (operator, 2026-12-20) the html download is the outline as "Save as" would keep it, named after the
# system (MKTD3.html): the page itself links ../css/ and ../js/, which a downloaded outline.html lost.
import os
import re
import sys
from pathlib import Path
from urllib.parse import urljoin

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


def outline_name(html: str, system: str) -> str:
    """The name of the outline, in the title of its page: MKTD1A for the outline of MKTD1 (html_common.ML, outline_name)."""
    title = re.search(r"<title>(\w+) outline</title>", html)
    return title[1] if title else system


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


def standalone(site: Path, page: str) -> str:
    html = (site / page).read_text(encoding="utf-8")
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
        scripts.append("<script>\n" + text + "\n</script>")
        return ""
    # [WHY] the scripts of the site are loaded with defer: written at the end of the body they run, as then,
    # after the page is read.
    html = SCRIPT.sub(script, html)
    html = LINK.sub(lambda m: m[0] if ABSOLUTE.match(m[2]) or m[2].startswith("//")
                    else f'{m[1]}="{urljoin(SITE_URL + page, m[2])}"', html)
    end = html.rfind("</body>")
    if end < 0:
        raise ValueError("no </body>")
    return html[:end] + "\n".join(scripts) + "\n" + html[end:]


def build(site: Path, system: str) -> bool:
    page = source(site, system).relative_to(site).as_posix()
    try:
        text = standalone(site, page)
        target = site / "outlines" / (outline_name(text, system) + ".html")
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
