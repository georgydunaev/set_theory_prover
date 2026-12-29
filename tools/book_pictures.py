#!/usr/bin/env python3
"""The pictures of the outlines in the book: SITE/<SYSTEM>/<SYSTEM>_outline.html -> OUT/<NAME>.png.

    python3 tools/book_pictures.py SITE OUT

Each picture is a screenshot of consecutive rows of a published outline, in the colours of the page. OUT is
foundations/generated/pictures. Run by tools/regen_site_detached.sh after the outlines are written, so that the
book shows the axioms as they are now. Exit status 1 if a row is not found or a picture cannot be taken.
"""
# [WHY] (operator, 2026-12-27) the picture in the book was taken by hand and showed a prototype for years.
# [WHY] The row numbers are hidden: they change with every new entry, and with them every picture would.
import sys
from pathlib import Path

from playwright.sync_api import sync_playwright

import outline_parts

# name of the picture, system, heading of the section (its beginning), first row, last row
PICTURES = (
    ("mktd1a_class_axioms", "MKTD1A", "Classes and sets", "axm_comprehension_elim", "axm_pair_set"),
    ("mktd2_axioms", "MKTD2", "Axioms as declared in the pedestal", "axm_extensionality", "axm_size_limitation"),
    ("mktd2_postulates", "MKTD2", "Postulates", "pst_dneg_elim", "pst_funext_small"),
)
PADDING = 10
WIDTH = 760          # of the rows, in pixels of the page; a longer line wraps, so that the print stays readable
STYLE = (".ol-num{display:none !important} body{max-width:none !important} "
         f".outline{{width:{WIDTH}px !important;white-space:pre-wrap !important}}")

# The HTML of the rows, or a message.
ROWS = """([heading, first, last]) => {
  const found = [];
  for (const section of document.querySelectorAll('details.ol-sec')) {
    if (!section.firstElementChild.textContent.trim().startsWith(heading)) continue;
    const rows = [...section.querySelectorAll('a.ol-name')].map(a => [a.textContent.trim(), a.parentElement]);
    const from = rows.findIndex(r => r[0] === first), to = rows.findIndex(r => r[0] === last);
    if (from < 0 || to < from) continue;
    const range = document.createRange();
    range.setStartBefore(rows[from][1]); range.setEndAfter(rows[to][1]);
    const box = document.createElement('div');
    box.append(range.cloneContents());
    found.push(box.innerHTML);
  }
  return found.length === 1 ? {html: found[0]} : found.length + ' sections "' + heading + '" have the rows ' + first + ' to ' + last;
}"""

# Leaves only these rows on the page and returns the rectangle of their text.
SHOW = """html => {
  document.body.innerHTML = '<main><div class="outline"></div></main>';
  const box = document.querySelector('.outline');
  box.innerHTML = html;
  const range = document.createRange();
  range.selectNodeContents(box);
  const boxes = [...range.getClientRects()].filter(b => b.width > 0 && b.height > 0);
  const left = Math.min(...boxes.map(b => b.left)), right = Math.max(...boxes.map(b => b.right));
  const top = Math.min(...boxes.map(b => b.top)), bottom = Math.max(...boxes.map(b => b.bottom));
  return {x: left + scrollX, y: top + scrollY, width: right - left, height: bottom - top};
}"""


def main(site: Path, out: Path) -> int:
    out.mkdir(parents=True, exist_ok=True)
    failed = 0
    with sync_playwright() as p:
        browser = p.chromium.launch()
        page = browser.new_page(viewport={"width": 1500, "height": 1000}, device_scale_factor=2)
        # [WHY] An outline has megabytes: a screenshot of the whole page takes many seconds, one of a few rows none.
        for system in dict.fromkeys(picture[1] for picture in PICTURES):
            address = (site / system / f"{system}_outline.html").resolve().as_uri()
            # the whole outline at the address of its first part, where its styles are found
            whole = outline_parts.published(site, system)
            page.route(address, lambda route: route.fulfill(body=whole, content_type="text/html; charset=utf-8"))
            page.goto(address, timeout=90000)
            page.add_style_tag(content=STYLE)
            wanted = [picture for picture in PICTURES if picture[1] == system]
            rows = [page.evaluate(ROWS, list(picture[2:])) for picture in wanted]
            for (name, *_), found in zip(wanted, rows):
                if isinstance(found, str):
                    print(f"FAIL {name}: {system}: {found}")
                    failed += 1
                    continue
                box = page.evaluate(SHOW, found["html"])
                clip = {"x": max(0, box["x"] - PADDING), "y": max(0, box["y"] - PADDING),
                        "width": box["width"] + 2 * PADDING, "height": box["height"] + 2 * PADDING}
                page.screenshot(path=str(out / f"{name}.png"), clip=clip, full_page=True)
                print(f"{name}.png: {round(clip['width'])} x {round(clip['height'])}")
        browser.close()
    return 1 if failed else 0


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    sys.exit(main(Path(sys.argv[1]), Path(sys.argv[2])))
