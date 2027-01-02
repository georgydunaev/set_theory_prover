"""Admissible constants and axioms of a theory file (.obt): what its users may use without seeing the model.

    AdmissibleConst TheReals : OrderedField := (realField ...) ;                    TheReals is a name for a model
    AdmissibleAxiom the_reals_complete : (SupremumLaw TheReals) := real_supremum ;      a theorem about this model
    AdmissibleConst root : Real with root_law : (Id Real (sq root) two) := proof ;  an element with this law; the proof shows that there is one

The file itself is checked with TheReals as an abbreviation and the_reals_complete as a theorem, so the type checker accepts an admissible axiom only if its
statement is proved about the model. The files that use this one see TheReals as a constant without rules, and its law as an axiom.

The third form is first the theorem root_law_exists : (Exists (root : Real) * (Id Real (sq root) two)), and behind it, for this file and its users, root is a
constant and root_law an axiom. Several constants are joined by `and`, and so are several laws; a law may name those before it:
`AdmissibleConst c : A and d : B with l : P and k : Q` is the theorem l_exists : (Exists (c : A) * (Exists (d : B) * (And (l : P) * Q))).

[WHY] The axiomatic method: a user proves from few axioms, the steps of the type checker do not go through the model, and the model may change. Nothing
is assumed: in a proof of a user the constant can be replaced by the model, or by the element that exists, and the axiom by its proof. So neither counts as
an assumption (`Files.assumed` in theory_files.py). The statement is written once, so the theorem and the axiom cannot differ.
Decision mktd3/admissible-axioms; tests/test_admissible.py.
"""
import re

WORDS = ("AdmissibleConst", "AdmissibleAxiom")
BEGIN = re.compile(r"^[ \t]*(AdmissibleConst|AdmissibleAxiom)\b", re.M)
HIDDEN = re.compile(r'"(?:[^"\\\n]|\\.)*"|#[^\n]*')
NAME = re.compile(r"[A-Za-z0-9_']+\Z")
NOT_ALONE = re.compile(r"^[ \t]*(Type|Thm|Schema|Example|Counterexample|abbrev\w+|Section)\b", re.M)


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


def typings(text, bare, start, end, fail):
    """[(name, type)] of "c : A and d : B"."""
    found = []
    while start < end:
        join = outside(bare, r"\band\b", start, end)
        stop = end if join < 0 else join
        colon = outside(bare, ":(?!=)", start, stop)
        name = bare[start:colon].strip() if colon >= 0 else ""
        if not NAME.match(name):
            fail("expected NAME : TYPE", start)
        found.append((name, uncommented(text[colon + 1:stop])))
        start = stop + len("and")
    return found


def proved(text):
    """(the text in which constants are abbreviations and admissible axioms are theorems, {a name: what it is}). "constant" and "axiom": the users see
    this, and the file itself the abbreviation or theorem; "constant that exists", "axiom that holds": all see it behind the theorem, which is "proved" and
    which the users do not see. Lines keep their numbers."""
    bare = blank(text)
    if not BEGIN.search(bare):
        return text, {}
    other = NOT_ALONE.search(bare)
    if other:
        # [WHY] A lemma here could be proved by computing in the model, and where files are joined to one text (Files.parts) its proof would fail.
        raise AdmissibleError(f"line {bare.count(chr(10), 0, other.start(1)) + 1}: a file with admissible constants or axioms proves and defines nothing else, but here is {other[1]}")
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
        constants, laws = (typings(text, bare, a, b, fail) for a, b in ((start, having), (having + len("with"), body)))
        law = laws[0][0] + "_exists"
        seen[law] = "proved"
        seen.update({name: "constant that exists" for name, _ in constants} | {name: "axiom that holds" for name, _ in laws})
        statement = "".join(f"(Exists ({c} : {t}) * " for c, t in constants) + "".join(f"(And ({a} : {t}) * " for a, t in laws[:-1]) + laws[-1][1]
        pieces += [text[at:m.start(1)], f"Thm {law} : {statement}{')' * (len(constants) + len(laws) - 1)} ", "\n" * text.count("\n", m.start(1), body),
                   text[body:end], " ;", *(f" Const {c} {c} : {t} ; End ;" for c, t in constants), "".join(f" Axm {a} : {t} ;" for a, t in laws)[:-2]]
        at = end
    return "".join(pieces) + text[at:], seen


def lines(text):
    """{a name that `and` or `with` gives in an admissible constant, or the theorem that it exists: its line}, for the pages that link to it."""
    bare, found = blank(text), {}
    for m in BEGIN.finditer(bare):
        end = bare.find(";", m.end())
        for name in re.finditer(r"^[ \t]*(and|with)\s+([A-Za-z0-9_']+)\s*:(?!=)", bare[:end if end >= 0 else None][m.end():], re.M):
            found[name[2]] = bare.count("\n", 0, m.end() + name.start(2)) + 1
            if name[1] == "with":
                found[name[2] + "_exists"] = found[name[2]]
    return found


def words(seen):
    """{a name that the users see: the word that declares it in the file}."""
    return {name: WORDS[shown.startswith("axiom")] for name, shown in seen.items() if shown != "proved"}


def for_users(text, seen):
    """What the users see: constants and axioms. text: the proved text, without its proofs (theory_files.without_proofs) or with them."""
    if not seen:
        return text
    bare, pieces, at = blank(text), [], 0
    for m in re.finditer(r"(?<![^\s;])(abbrevTerm|Thm|Schema)\s+([A-Za-z0-9_']+)", bare):
        if m[2] not in seen:
            continue
        shown, end = seen[m[2]], bare.index(";", m.end())
        statement = text[m.end():outside(bare, ":=", m.end(), end)].rstrip()
        if shown == "proved":       # its constants and axioms stand behind it
            end += 1
        written = {"proved": "", "constant": f"Const {m[2]} {m[2]}{statement} ; End", "axiom": f"Axm {m[2]}{statement}"}[shown]
        pieces += [text[at:m.start()], written, " " + "\n" * text.count("\n", m.start(), end)]
        at = end
    return "".join(pieces) + text[at:]
