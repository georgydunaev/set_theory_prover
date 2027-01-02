"""Admissible constants and axioms of a theory file (.obt): what its users may use without seeing the model.

    AdmissibleConst Reals : OrderedField := (realField ...) ;                       Reals is a name for a model
    AdmissibleAxiom reals_complete : (SupremumLaw Reals) := real_supremum ;         a theorem about this model
    AdmissibleConst root : Real with root_law : (Id Real (sq root) two) := proof ;  some element with this law; the proof shows that there is one

The file itself is checked with Reals as an abbreviation and reals_complete as a theorem, so the type checker accepts an admissible axiom only if its
statement is proved about the model. The third form is checked as the theorem (Exists (root : Real) * (Id Real (sq root) two)). The files that use this one
see Reals and root as constants without rules, and the two laws as axioms.

[WHY] The axiomatic method: a user proves from few axioms, the steps of the type checker do not go through the model, and the model may change. Nothing
is assumed: in a proof of a user the constant can be replaced by the model, or by the element that exists, and the axiom by its proof. So neither counts as
an assumption (theory_files.assumed_constants gets the text in which they are proved). The statement is written once, so the theorem and the
axiom cannot differ. Decision mktd3/admissible-axioms; tests/test_admissible.py.
"""
import re

WORDS = ("AdmissibleConst", "AdmissibleAxiom")
BEGIN = re.compile(r"^[ \t]*(AdmissibleConst|AdmissibleAxiom)\b", re.M)
HIDDEN = re.compile(r'"(?:[^"\\\n]|\\.)*"|#[^\n]*')
NAME = re.compile(r"[A-Za-z0-9_']+\Z")
NOT_ALONE = re.compile(r"^[ \t]*(Type|Const|Axm|Thm|Schema|Example|Counterexample|abbrev\w+|Section)\b", re.M)


class AdmissibleError(Exception):
    """A form that is not one of the three above."""


def blank(text):
    """The text with blanks for its strings and comments; each character keeps its place."""
    return HIDDEN.sub(lambda m: " " * len(m[0]), text)


def uncommented(text):
    """The text on one line, without its comments."""
    return " ".join(HIDDEN.sub(lambda m: m[0] if m[0][0] == '"' else " ", text).split())


def outside(text, sign, start, end):
    """The place of the first `sign` outside of parentheses, or -1."""
    depth = 0
    for m in re.compile(r"[()]|" + sign).finditer(text, start, end):
        if m[0] in "()":
            depth += 1 if m[0] == "(" else -1
        elif depth == 0:
            return m.start()
    return -1


def proved(text):
    """(the text in which constants are abbreviations and admissible axioms are theorems, {name of an abbreviation or theorem: what the users see:
    "constant", "axiom" or (constant, axiom)}). Lines keep their numbers."""
    bare = blank(text)
    if not BEGIN.search(bare):
        return text, {}
    other = NOT_ALONE.search(bare)
    if other:
        # [WHY] A lemma here could be proved by computing in the model, and where files are joined to one text (Files.parts) its proof would fail.
        raise AdmissibleError(f"line {bare.count(chr(10), 0, other.start(1)) + 1}: a file with admissible constants or axioms declares nothing else, but here is {other[1]}")
    pieces, at, seen = [], 0, {}
    for m in BEGIN.finditer(bare):
        def fail(message, place=m.start(1)):
            raise AdmissibleError(f"line {bare.count(chr(10), 0, place) + 1}: {message}")
        start, end = m.end(), bare.find(";", m.end())
        colon, body = (outside(bare, sign, start, end) for sign in (":(?!=)", ":="))
        if end < 0 or colon < 0 or body < colon:
            fail(f'expected {m[1]} NAME : TYPE := {"MODEL" if m[1] == WORDS[0] else "PROOF"} ;')
        name = bare[start:colon].split()[0] if bare[start:colon].split() else ""
        alone = NAME.match(bare[start:colon].strip())
        if m[1] == "AdmissibleAxiom":
            seen[name] = "axiom"
            pieces += [text[at:m.start(1)], "Thm" if alone else "Schema"]
            at = start
            continue
        if not alone:
            fail("an admissible constant has no parameters: declare a function")
        having = outside(bare, r"\bwith\b", colon, body)
        if having < 0:
            seen[name] = "constant"
            pieces += [text[at:m.start(1)], "abbrevTerm"]
            at = start
            continue
        law = outside(bare, ":(?!=)", having, body)
        axiom = bare[having + len("with"):law].strip() if law >= 0 else ""
        if not NAME.match(axiom):
            fail("expected with NAME : LAW", having)
        seen[axiom + "_exists"] = (name, axiom)
        pieces += [text[at:m.start(1)], f"Thm {axiom}_exists : (Exists ({name} : ", uncommented(text[colon + 1:having]), ") * ",
                   "\n" * text.count("\n", m.start(1), body), uncommented(text[law + 1:body]), ") "]
        at = body
    return "".join(pieces) + text[at:], seen


def existing(seen):
    """Those of the third form."""
    return {name: shown for name, shown in seen.items() if isinstance(shown, tuple)}


def words(seen):
    """{a name that the users see: the word that declares it in the file}."""
    found = {name: WORDS[shown == "axiom"] for name, shown in seen.items() if isinstance(shown, str)}
    for constant, axiom in existing(seen).values():
        found.update({constant: WORDS[0], axiom: WORDS[1]})
    return found


def symbols(seen):
    """The names of constants that the proved text does not declare."""
    return frozenset(name for shown in existing(seen).values() for name in shown)


def for_users(text, seen):
    """What the users see: constants and axioms. text: the proved text, without its proofs (theory_files.without_proofs) or with them."""
    if not seen:
        return text
    bare, pieces, at = blank(text), [], 0
    for m in re.finditer(r"(?<![^\s;])(abbrevTerm|Thm|Schema)\s+([A-Za-z0-9_']+)", bare):
        if m[2] not in seen:
            continue
        shown, end = seen[m[2]], bare.index(";", m.end())
        body = outside(bare, ":=", m.end(), end)
        statement = text[m.end():body].rstrip()
        if shown == "constant":
            written = f"Const {m[2]} {m[2]}{statement} ; End"
        elif shown == "axiom":
            written = f"Axm {m[2]}{statement}"
        else:
            # " : (Exists (c : T) * LAW)"
            inner = blank(statement)
            a = re.compile(r"\s*:\s*\(\s*Exists\s*\(").match(inner)
            b = outside(inner, r"\*", a.end() - 1, len(inner) - 1)
            written = f"Const {shown[0]} {text_between(statement, a.end(), b)} ; End ; Axm {shown[1]} : {statement[b + 1:-1].strip()}"
        pieces += [text[at:m.start()], written, " " + "\n" * text.count("\n", m.start(), end)]
        at = end
    return "".join(pieces) + text[at:]


def text_between(statement, start, star):
    """"c : T" of "(c : T) *"."""
    return statement[start:star].rstrip()[:-1].strip()
