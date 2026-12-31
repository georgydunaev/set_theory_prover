"""A long statement on several lines: lines(html, width) breaks the HTML of a formula at its connectives, as deep inside its brackets as is needed.

Used by tools/library_outlines.py for the library Selector proofs. Only spaces of the text are replaced by the ends of lines, so the
formula stays the same, and a copied statement is one line again (js/formula_display.js of the site).
"""
# [WHY] The definitions of codes, such as definition_of_isTight, have more than a thousand signs, and nobody finds the matching bracket in such a paragraph.
import html as escapes
import re

PIECE = re.compile(r"&[^;\s]*;|<[^>]*>|.", re.S)
OPEN, CLOSE = "([{⟨", ")]}⟩"
CONNECTIVES = ("⟷", "⟶", "∨", "∧", "=", "∈")     # the one that binds weakest first; they stand at the beginning of a line
STEP = "  "


def signs(html):
    """[(text, html)]: the characters, those of a word or of a quoted name together. A tag goes with the character behind or before it."""
    out, before, word = [], "", False
    quoted = None
    for piece in PIECE.findall(html):
        if piece.startswith("<") and len(piece) > 1:
            if piece.startswith("</") and out:
                out[-1][1] += piece
            else:
                before += piece
                word = False
            continue
        text = escapes.unescape(piece)
        letter = text.isalnum() or text in "_′"
        if quoted or (word and letter and not before):
            out[-1][0] += text
            out[-1][1] += before + piece
        else:
            out.append([text, before + piece])
        before = ""
        if quoted:
            quoted = None if text == quoted else quoted
        elif text == '"':
            quoted = text
        word = letter
    if before:
        raise ValueError("a tag without a sign: " + before)
    return out


def tree(items):
    """The signs with each pair of brackets as one item [open, items, close]."""
    stack = [[]]
    opened = []
    for item in items:
        if item[0] in tuple(OPEN):
            opened.append(item)
            stack.append([])
        elif item[0] in tuple(CLOSE) and opened:
            inner = stack.pop()
            stack[-1].append([opened.pop(), inner, item])
        else:
            stack[-1].append(item)
    if opened:
        raise ValueError("a bracket is not closed")
    return stack[0]


def is_group(item):
    return len(item) == 3


def flat(items):
    return "".join(i[0][1] + flat(i[1]) + i[2][1] if is_group(i) else i[1] for i in items)


def size(items):
    return sum(size(i[1]) + 2 if is_group(i) else len(i[0]) for i in items)


def trimmed(items):
    while items and items[0][0] == " ":
        items = items[1:]
    while items and items[-1][0] == " ":
        items = items[:-1]
    return items


def parts(items):
    """The items cut at their weakest connective, or behind each comma: the pieces. "∀x ∈ s." stays in one piece."""
    bound, inside = set(), False        # the items between a quantifier and its dot
    for item in items:
        inside = item[0] in ("∀", "∃") or (inside and item[0] != ".")
        if inside:
            bound.add(id(item))

    def cut(at, behind):
        found = [[]]
        for item in items:
            if item[0] == at and not behind and id(item) not in bound:
                found.append([])
            found[-1].append(item)
            if item[0] == at and behind and id(item) not in bound:
                found.append([])
        return [p for p in map(trimmed, found) if p]
    top = [i[0] for i in items if not is_group(i) and id(i) not in bound]
    if "," in top:
        return cut(",", True)
    for sign in CONNECTIVES:
        if sign in top:
            return cut(sign, False)
    return [items]


def goes_on(piece):
    """For ∧ (B ∧ C), a piece of A ∧ (B ∧ C): the brackets with the rest of the chain, else None."""
    if len(piece) == 3 and piece[1][0] == " " and is_group(piece[2]) and piece[2][0][0] == "(":
        inner = parts(piece[2][1])
        if len(inner) > 1 and inner[1][0][0] == piece[0][0]:
            return piece[2]
    return None


def body_start(items):
    """Where the formula behind the quantifiers at the beginning starts, as in "⊢ ∀x ∈ s. ∀y. ...", or 0."""
    start = 0
    inside = False
    for i, item in enumerate(items):
        if item[0] in ("∀", "∃"):
            inside = True
        elif inside and item[0] == ".":
            inside, start = False, i + 1
        elif not inside and item[0] not in (" ", "⊢"):
            break
    while 0 < start < len(items) and items[start][0] == " ":
        start += 1
    return start if start < len(items) else 0


def laid(items, indent, room, width):
    """The items as HTML; room: how many signs still fit on the line on which they begin."""
    if size(items) <= room:
        return flat(items)
    pieces = parts(items)
    if len(pieces) == 2 and pieces[1][0][0] in ("=", "∈") and size(pieces[0]) <= 8:      # [WHY] "(z" alone on a line says nothing
        start = flat(pieces[0]) + " " + flat(pieces[1][:2])
        return start + laid(pieces[1][2:], indent, room - size(pieces[0]) - 3, width)
    if len(pieces) > 1:
        out = [laid(pieces[0], indent, room, width)]
        used = size(pieces[0]) + (width - room)
        listed = pieces[0][-1][0] == ","
        for piece in pieces[1:]:
            if listed and used + 1 + size(piece) <= width:      # short members of a list share a line
                out.append(" " + flat(piece))
                used += 1 + size(piece)
            else:
                chain = goes_on(piece)
                if chain and size(piece) > width - len(indent):     # [WHY] a long chain would move to the right with each member
                    out.append("\n" + indent + flat(piece[:2]) + chain[0][1] + laid(chain[1], indent, width - len(indent) - 3, width) + chain[2][1])
                    continue
                out.append("\n" + indent + laid(piece, indent + STEP, width - len(indent), width))
                used = len(indent) + size(piece)
        return "".join(out)
    start = body_start(items)
    if start and len(indent) + 30 < width:
        body = items[start:]
        first = parts(body[0][1])[0] if is_group(body[0]) else body
        if size(first) + 1 > room - size(items[:start]):    # [WHY] else a line ends inside Proves(peano_arithmetic, ...)
            return flat(trimmed(items[:start])) + "\n" + indent + laid(body, indent + STEP, width - len(indent), width)
    out = []
    for i, item in enumerate(items):
        rest = size(items[i + 1:])
        if is_group(item) and size([item]) + min(rest, 3) > room:
            out.append(item[0][1] + laid(item[1], indent + STEP, room - 1, width) + item[2][1])
            room = width - len(indent) - 12
        else:
            out.append(flat([item]))
            room -= size([item])
    return "".join(out)


def lines(html, width=110, indent=STEP):
    """html, on one line if it is not longer than width."""
    items = tree(signs(html))
    return html if size(items) <= width else laid(items, indent + STEP, width - len(indent), width)
