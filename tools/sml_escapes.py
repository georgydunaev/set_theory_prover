#!/usr/bin/env python3
"""SML escape audit (#8114).

Non-ASCII and control characters are defined once, as \\ddd escapes, in program/shared/libs/unicodedefs.ML.
Every other SML file uses them by name.  Only string and character literals are checked: comments
may contain anything (operator, 2026-12-02).  The gate runs the stricter, repository-wide
tests/test_unicode_in_source.py; this tool keeps the per-file view and the inventory.

  python3 tools/sml_escapes.py check            # exit 1 if a \\ddd escape occurs in a string/char outside unicodedefs.ML
  python3 tools/sml_escapes.py inventory        # distinct escaped characters in string literals
"""
import os, re, sys, unicodedata, collections

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PROG = os.path.join(ROOT, 'program')
ALLOWED = {os.path.join('shared', 'libs', 'unicodedefs.ML')}
ESC = re.compile(r'\\(\d{3})')

def tokens(src):
    """Yield (kind, text) with kind in code / comment / string / char."""
    i, n, buf = 0, len(src), []
    while i < n:
        if src.startswith('(*', i):
            if buf: yield 'code', ''.join(buf); buf = []
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith('(*', j): depth += 1; j += 2
                elif src.startswith('*)', j): depth -= 1; j += 2
                else: j += 1
            yield 'comment', src[i:j]; i = j
        elif src[i] == '"' or (src[i] == '#' and i + 1 < n and src[i + 1] == '"'):
            if buf: yield 'code', ''.join(buf); buf = []
            kind = 'char' if src[i] == '#' else 'string'
            j = i + (2 if kind == 'char' else 1)
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            yield kind, src[i:j + 1]; i = j + 1
        else:
            buf.append(src[i]); i += 1
    if buf: yield 'code', ''.join(buf)

def ml_files():
    for d, _, fs in os.walk(PROG):
        for f in fs:
            if f.endswith('.ML'):
                p = os.path.join(d, f)
                yield os.path.relpath(p, PROG), p

def decode_run(run):
    return bytes(int(x) for x in ESC.findall(run)).decode('utf-8', errors='replace')

def check():
    bad = collections.Counter()
    for rel, p in ml_files():
        if rel in ALLOWED: continue
        for kind, t in tokens(open(p, encoding='latin-1').read()):
            if kind not in ('string', 'char'): continue  # [WHY] comments are free
            k = len(ESC.findall(t))
            if k: bad[(rel, kind)] += k
    for (rel, kind), k in sorted(bad.items()):
        print(f'{k:6d} {kind:8s} {rel}')
    print('escapes in strings/chars outside unicodedefs.ML:', sum(bad.values()))
    return 1 if bad else 0

def inventory():
    cnt = collections.Counter()
    for rel, p in ml_files():
        if rel in ALLOWED: continue
        for kind, t in tokens(open(p, encoding='latin-1').read()):
            if kind in ('string', 'char'):
                for m in re.finditer(r'(\\\d{3})+', t):
                    for ch in decode_run(m.group(0)): cnt[ch] += 1
    for ch, k in cnt.most_common():
        print(f'{k:5d} U+{ord(ch):04X} {ch} {unicodedata.name(ch, "?")}')

if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'check'
    sys.exit({'check': check, 'inventory': inventory}[cmd]() or 0)
