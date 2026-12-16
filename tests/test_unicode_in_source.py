#!/usr/bin/env python3
"""Unicode in SML string literals: detect and report.

Rule (operator, 2026-12-02): no Unicode characters in SML strings. Every such character is defined
once, in program/shared/libs/unicodedefs.ML, and used elsewhere only as a named variable joined into
strings, e.g. "text " ^ s_derives ^ " more". Comments may contain any characters.

Simple on purpose: only string literals that open and close on one line, in SML code outside
comments. Reported in such a literal:
  - a raw non-ASCII character;
  - a numeric escape \\ddd (Unicode bytes such as \\226\\138\\162, and codes such as \\027);
  - a \\uXXXX escape.

  python3 tests/test_unicode_in_source.py            # count per file; exit 1 if anything found
  python3 tests/test_unicode_in_source.py --list     # every literal: file:line and the literal
"""
import io
import os
import re
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCAN_DIRS = ['program', 'tests', 'examples', 'variants', 'stdlib', 'tools']
SKIP_DIR_NAMES = {'archive', 'frozen', '__pycache__', '.git'}
ALLOWED = {os.path.join('program', 'shared', 'shared', 'libs', 'unicodedefs.ML')}
SML_EXT = ('.ML', '.sml', '.sig', '.fun')

# Inside a literal: a non-ASCII character, or a numeric or \u escape that is not an escaped backslash.
BAD = re.compile(r'[^\x00-\x7f]|(?<!\\)(?:\\\\)*\\(?:\d{3}|u[0-9A-Fa-f]{4})')


def one_line_strings(src):
    """Yield (line number, literal) for each string literal outside comments that ends on the
    line where it starts. Comments nest, as in SML."""
    i, n, line, depth = 0, len(src), 1, 0
    while i < n:
        c = src[i]
        if c == '\n':
            line += 1; i += 1
        elif src.startswith('(*', i):
            depth += 1; i += 2
        elif depth and src.startswith('*)', i):
            depth -= 1; i += 2
        elif not depth and c == '"':
            j = i + 1
            while j < n and src[j] not in '"\n':
                j += 2 if src[j] == '\\' else 1
            if j < n and src[j] == '"':
                yield line, src[i:j + 1]
                i = j + 1
            else:                         # multi-line string: not checked
                i = j
        else:
            i += 1


def sml_files():
    for top in SCAN_DIRS:
        for dirpath, dirnames, filenames in os.walk(os.path.join(ROOT, top)):
            dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIR_NAMES)
            for name in sorted(filenames):
                rel = os.path.relpath(os.path.join(dirpath, name), ROOT)
                if name.endswith(SML_EXT) and rel not in ALLOWED:
                    yield rel


def findings_in(rel):
    with open(os.path.join(ROOT, rel), encoding='utf-8', errors='replace') as fh:
        src = fh.read()
    return [(ln, lit) for ln, lit in one_line_strings(src) if BAD.search(lit)]


def scan():
    return {rel: f for rel in sml_files() for f in [findings_in(rel)] if f}


def report(found, listing=False, stream=sys.stdout):
    if listing:
        for rel, items in found.items():
            for ln, lit in items:
                stream.write('%s:%d: %s\n' % (rel, ln, lit[:150]))
    else:
        for rel, items in sorted(found.items(), key=lambda kv: -len(kv[1])):
            stream.write('%6d  %s\n' % (len(items), rel))
    total = sum(len(v) for v in found.values())
    stream.write('String literals with Unicode or numeric escapes outside %s: %d in %d files\n'
                 % (', '.join(sorted(ALLOWED)), total, len(found)))
    return total


class UnicodeInStringsTest(unittest.TestCase):
    def test_detector(self):
        src = ('val a = "ok \\\\u2022 \\n"  (* comment "\\226\\138\\162" \u22a2 is fine *)\n'
               'val b = "x \\226\\138\\162" ^ "\\027[0m" ^ "\u2200" ^ "\\u21be"\n')
        hits = [ln for ln, lit in one_line_strings(src) if BAD.search(lit)]
        self.assertEqual(hits, [2, 2, 2, 2])

    def test_no_unicode_in_strings(self):
        found = scan()
        if found:
            buf = io.StringIO()
            report(found, stream=buf)
            self.fail('Write characters by name (program/shared/libs/unicodedefs.ML), not inside '
                      'strings.\n' + buf.getvalue()
                      + 'Details: python3 tests/test_unicode_in_source.py --list')


if __name__ == '__main__':
    sys.exit(1 if report(scan(), listing='--list' in sys.argv[1:]) else 0)
