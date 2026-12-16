#!/usr/bin/env python3
"""HTML tags in SML string literals: detect and report.

Rule (operator, 2026-12-02): HTML is not hard-coded. program/shared/html/htmltags.ML is the only SML file
that spells tags; generators call its functions (htCode body, htAA [htAttr "href" url] body,
htDivOpenA ..., htDoctype, htComment ...). "Style needs to be changed? Then one change in one
file is enough to change it everywhere."

Simple on purpose, like tests/test_unicode_in_source.py: only string literals that open and close
on one line, in SML code outside comments. Reported: an HTML start or end tag of a known element
(<code, </p, ...), "<!--" and "<!DOCTYPE".

  python3 tests/test_html_in_source.py            # count per file; exit 1 if anything found
  python3 tests/test_html_in_source.py --list     # every literal: file:line and the literal
"""
import io
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import test_unicode_in_source as U  # noqa: E402  (shared scanner of one-line string literals)

ROOT = U.ROOT
ALLOWED = {os.path.join('program', 'shared/html/htmltags.ML')}

HTML_TAGS = set('''a abbr address article aside b blockquote body br button caption cite code col
colgroup dd del details dfn div dl dt em fieldset figcaption figure footer form h1 h2 h3 h4 h5 h6
head header hr html i img input kbd label legend li link main mark meta nav noscript ol optgroup
option output p pre q s samp script section select small source span strong style sub summary sup
table tbody td template textarea tfoot th thead time title tr u ul var wbr svg path text g line
rect circle polyline polygon defs marker tspan math mi mo mn msub msup mrow'''.split())

TAG = re.compile(r'<!--|<!DOCTYPE|</?(?:' + '|'.join(sorted(HTML_TAGS, key=len, reverse=True))
                 + r')(?=[\s/>]|\\[nt"])', re.I)


def findings_in(rel):
    with open(os.path.join(ROOT, rel), encoding='utf-8', errors='replace') as fh:
        src = fh.read()
    return [(ln, lit) for ln, lit in U.one_line_strings(src) if TAG.search(lit)]


def scan():
    found = {}
    for rel in U.sml_files():
        if rel in ALLOWED:
            continue
        items = findings_in(rel)
        if items:
            found[rel] = items
    return found


def report(found, listing=False, stream=sys.stdout):
    if listing:
        for rel, items in found.items():
            for ln, lit in items:
                stream.write('%s:%d: %s\n' % (rel, ln, lit[:150]))
    else:
        for rel, items in sorted(found.items(), key=lambda kv: -len(kv[1])):
            stream.write('%6d  %s\n' % (len(items), rel))
    total = sum(len(v) for v in found.values())
    stream.write('String literals with HTML tags outside %s: %d in %d files\n'
                 % (', '.join(sorted(ALLOWED)), total, len(found)))
    return total


class HtmlInSourceTest(unittest.TestCase):
    def test_detector(self):
        src = ('val a = "x < y, a -> b, </dev/null, <not x=y>"  (* "<code>" in a comment is fine *)\n'
               'val b = "<code>" ^ "</p>" ^ "<a href=\\"u\\">" ^ "<!-- c -->" ^ "<!DOCTYPE html>" ^ "<br>"\n')
        hits = [ln for ln, lit in U.one_line_strings(src) if TAG.search(lit)]
        self.assertEqual(hits, [2, 2, 2, 2, 2, 2])

    def test_no_html_tags_outside_htmltags(self):
        found = scan()
        if found:
            buf = io.StringIO()
            report(found, stream=buf)
            self.fail('Produce HTML with the functions of program/shared/html/htmltags.ML.\n' + buf.getvalue()
                      + 'Details: python3 tests/test_html_in_source.py --list')


if __name__ == '__main__':
    sys.exit(1 if report(scan(), listing='--list' in sys.argv[1:]) else 0)
