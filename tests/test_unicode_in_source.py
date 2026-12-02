#!/usr/bin/env python3
"""Unicode and escape codes in SML source: detect and report.

Rule (operator, 2026-12-02): every Unicode character is defined once, in
program/libs/unicodedefs.ML, and every other SML file uses it only as a named variable joined
into strings, e.g. "text " ^ sDerives ^ " more". Numeric escape codes are unreadable whatever
character they stand for, so control characters such as ESC (\\027) are named there too.

This test reports, in every SML file except program/libs/unicodedefs.ML (code, strings and
comments alike):
  raw                 a raw non-ASCII character;
  ddd-escape          \\ddd escapes encoding a non-ASCII character (UTF-8 bytes, ddd >= 128);
  ascii-ddd-escape    \\ddd escapes below 128, e.g. \\027 (ESC) or \\039 (apostrophe);
  u-escape            an SML \\uXXXX escape;
  foreign-escape,     the same written after an escaped backslash (\\\\033, \\\\u2022): the SML
  foreign-u-escape    string holds a backslash, and the generated shell/JavaScript/Python turns
                      it into the character (\\ddd read there as octal, \\033 = ESC).
Symbolic escapes such as \\n, \\t, \\" and \\\\ are not reported.

  python3 tests/test_unicode_in_source.py            # summary per file; exit 1 if anything found
  python3 tests/test_unicode_in_source.py --list     # every occurrence: file:line, kind, character
  python3 -m unittest discover -s tests -p test_unicode_in_source.py
"""
import collections
import io
import os
import re
import sys
import unicodedata
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCAN_DIRS = ['program', 'tests', 'examples', 'variants', 'stdlib', 'tools']
SKIP_DIR_NAMES = {'archive', 'frozen', '__pycache__', '.git'}
ALLOWED = {os.path.join('program', 'libs', 'unicodedefs.ML')}
SML_EXT = ('.ML', '.sml', '.sig', '.fun')

# Group 1: the escaped backslashes (\\) in front. An odd number of backslashes before ddd / uXXXX
# makes an SML escape; an even number (at least two) leaves a backslash in the string, which the
# generated JavaScript/Python/LaTeX reads as an escape ("foreign").
DDD_RUN = re.compile(r'(?<!\\)((?:\\\\)*)(\\?)((?:\d{3})(?:\\\d{3})*)')
U_ESC = re.compile(r'(?<!\\)((?:\\\\)*)(\\?)(u[0-9A-Fa-f]{4})')
RAW = re.compile(r'[^\x00-\x7f]+')


def sml_files():
    for top in SCAN_DIRS:
        for dirpath, dirnames, filenames in os.walk(os.path.join(ROOT, top)):
            dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIR_NAMES)
            for name in sorted(filenames):
                if name.endswith(SML_EXT):
                    rel = os.path.relpath(os.path.join(dirpath, name), ROOT)
                    if rel not in ALLOWED:
                        yield rel


def _show(ch):
    """Readable form of one character: control characters by name."""
    if ord(ch) < 32 or ord(ch) == 127:
        return {27: 'ESC', 7: 'BEL', 8: 'BS', 0: 'NUL', 127: 'DEL'}.get(ord(ch), 'CTRL-%d' % ord(ch))
    return ch


def _decode_run(run):
    """(kind, what the run of \\ddd escapes stands for)."""
    values = [int(d) for d in re.findall(r'\\(\d{3})', run)]
    if all(v < 128 for v in values):
        return 'ascii-ddd-escape', ' '.join(_show(chr(v)) for v in values)
    try:
        return 'ddd-escape', bytes(v for v in values if v < 256).decode('utf-8')
    except UnicodeDecodeError:
        return 'ddd-escape', '<invalid UTF-8>'


def _line_findings(line):
    """List of (kind, text in the source, what it stands for) for one line."""
    out = [('raw', m.group(0), m.group(0)) for m in RAW.finditer(line)]
    for m in DDD_RUN.finditer(line):
        if not (m.group(1) or m.group(2)):
            continue                      # plain digits, not an escape
        if m.group(2):
            kind, shown = _decode_run('\\' + m.group(3))
        else:                             # other languages read \ddd as octal
            codes = [int(d, 8) for d in re.findall(r'\d{3}', m.group(3)) if set(d) <= set('01234567')]
            kind = 'foreign-escape'
            shown = 'octal: ' + ' '.join(_show(chr(c)) for c in codes) if codes else 'not octal'
        out.append((kind, m.group(0), shown))
    for m in U_ESC.finditer(line):
        if not (m.group(1) or m.group(2)):
            continue                      # the letter u, not an escape
        kind = 'u-escape' if m.group(2) else 'foreign-u-escape'
        out.append((kind, m.group(0), _show(chr(int(m.group(3)[1:], 16)))))
    return out


def findings_in(rel):
    """List of (line number, kind, text, what it stands for) for one file."""
    with open(os.path.join(ROOT, rel), 'rb') as fh:
        text = fh.read().decode('utf-8', errors='replace')
    return [(n,) + f for n, line in enumerate(text.splitlines(), 1) for f in _line_findings(line)]


def scan():
    found = {}
    for rel in sml_files():
        items = findings_in(rel)
        if items:
            found[rel] = items
    return found


def report(found, listing=False, stream=sys.stdout):
    total = sum(len(v) for v in found.values())
    kinds = collections.Counter(k for v in found.values() for (_, k, _, _) in v)
    if listing:
        for rel, items in found.items():
            for lineno, kind, raw, shown in items:
                stream.write('%s:%d: %s %s  (%s)\n' % (rel, lineno, kind, raw, shown))
    else:
        for rel, items in sorted(found.items(), key=lambda kv: -len(kv[1])):
            stream.write('%6d  %s\n' % (len(items), rel))
    stream.write('Unicode / escape codes in SML source outside %s: %d occurrences in %d files (%s)\n'
                 % (', '.join(sorted(ALLOWED)), total, len(found),
                    ', '.join('%s %d' % kv for kv in sorted(kinds.items())) or 'none'))
    return total


class UnicodeInSourceTest(unittest.TestCase):
    def test_detector_sees_every_kind(self):
        line = r'"\226\138\162" \\u2022 \u21be \\\\ \n \027[0m \\226' + '\u2200'
        kinds = sorted(k for (k, _, _) in _line_findings(line))
        self.assertEqual(kinds, ['ascii-ddd-escape', 'ddd-escape',
                                 'foreign-escape', 'foreign-u-escape', 'raw', 'u-escape'])
        self.assertEqual(_decode_run(r'\226\138\162'), ('ddd-escape', '\u22a2'))
        self.assertEqual(_decode_run(r'\027'), ('ascii-ddd-escape', 'ESC'))

    def test_no_unicode_or_escape_codes_outside_unicodedefs(self):
        found = scan()
        if found:
            buf = io.StringIO()
            report(found, stream=buf)
            self.fail('Characters must be defined in program/libs/unicodedefs.ML and used by '
                      'name.\n' + buf.getvalue()
                      + 'Details: python3 tests/test_unicode_in_source.py --list')


if __name__ == '__main__':
    sys.exit(1 if report(scan(), listing='--list' in sys.argv[1:]) else 0)
