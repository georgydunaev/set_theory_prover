"""What ./obelisk prints when it refuses a .mktd1 or .mktd3 file: where the mistake is, what was expected, what was found,
and what to try. The two languages have a function each, because their mistakes are different.

[WHY] The checkers are not changed for this. A message that no rule here knows is printed as the checker wrote it, so a
missing explanation hides nothing.
"""
import difflib
import re
from typing import NamedTuple, Optional


class Refusal(NamedTuple):
    problem: str
    line: Optional[int] = None
    inside: str = ""            # "lemma t_wrong", "theorem t_b"
    formulas: tuple = ()        # (label, formula), such as ("expected", "z in B")
    advice: str = ""


# The signs of the site and how a .mktd1 file writes them (NOTATION.txt).
ASCII_OF_SIGN = {"∈": "in", "⊆": "c=", "∧": "/\\", "∨": "\\/", "¬": "~", "∀": "forall", "∃": "exists", "⟶": "-->",
                 "→": "-->", "⟷": "<-->", "↔": "<-->", "⊥": "Bot", "∪": "u+", "∅": "emp"}


def shown(file: str, refusal: Refusal) -> str:
    place = "".join([f", line {refusal.line}" if refusal.line else "", f", in the {refusal.inside}" if refusal.inside else ""])
    width = max((len(label) for label, _ in refusal.formulas), default=0)
    lines = [f"[FAIL] '{file}'{place}:", f"  {refusal.problem}"]
    lines += [f"    {label:<{width}}  {formula}" for label, formula in refusal.formulas]
    if refusal.advice:
        lines.append(f"  Try: {refusal.advice}")
    return "\n".join(lines)


def line_of(source: str, position: int) -> int:
    return source.count("\n", 0, position) + 1


def labelled(message: str, labels: dict) -> tuple:
    """The lines "  label: formula" of a message, with the names that `labels` gives them."""
    found = [(labels[m.group(1)], m.group(2).strip()) for m in re.finditer(r"^ *(\w+): +(.*)$", message, re.M) if m.group(1) in labels]
    return tuple(found)


# ---- .mktd1 ----

def mktd1_place(source: str, lemma: str, step: str) -> Optional[int]:
    """The line of a step of a lemma, or of the lemma if several steps begin alike."""
    # [WHY] The reader works on the text without its comments and lines; the step is found again by its first words.
    head = re.search(rf"^[ \t]*(?:lemma|rule|definition)\s+{re.escape(lemma)}\b", source, re.M)
    if not head:
        return None
    end = re.compile(r"^(?:lemma|rule|definition)\s", re.M).search(source, head.end())
    body_end = end.start() if end else len(source)
    words = step.split()
    if words:
        steps = [m.start() for m in re.finditer(r"\b" + r"\s+".join(map(re.escape, words)) + r"(?![\w'])", source[head.end():body_end])]
        if len(steps) == 1:
            return line_of(source, head.end() + steps[0])
    return line_of(source, head.start())


def explain_mktd1(message: str, path: str, source: str) -> Refusal:
    """`message` is that of Mktd1Reader.Mktd1Error: "PATH: LEMMA: STEP: what is wrong", and lines with formulas."""
    text = message.removeprefix(path + ": ")
    first, _, _ = text.partition("\n")
    m = re.match(r"([\w'\\{}]+): (.*)", first)
    lemma, rest = (m.group(1), m.group(2)) if m and re.search(rf"^[ \t]*(?:lemma|rule|definition)\s+{re.escape(m.group(1))}\b", source, re.M) else ("", first)
    step = re.match(r"((?:have|note|obtain|assume) [\w']+|show|cases)\b", rest)
    what = step.group(1) if step else ""
    line = mktd1_place(source, lemma, what) if lemma else None
    inside = f"lemma {lemma}" if lemma else ""
    formulas = labelled(text, {"expected": "expected", "found": "found", "rule": "the rule", "fact": "the fact"})

    if "the justification proves another formula" in rest:
        return Refusal(f"The step `{what}` states one formula, but its justification proves another.", line, inside, formulas,
                       "a justification for the expected formula, or state the formula that was found.")
    if "the steps prove another statement" in rest:
        return Refusal("The steps are correct, but together they prove another statement than the lemma.", line, inside, formulas,
                       "compare `take`, `assume` and the last `show` with the statement, from left to right.")
    if "the rule does not apply to this fact" in rest:
        return Refusal("A rule is used with a fact that is not its premise.", line, inside, formulas,
                       "give a fact that is the premise, the part to the left of the first `-->`. A name of a bound variable counts, too.")
    m = re.search(r"unknown justification (\S+)", rest)
    if m:
        name = m.group(1)
        known = set(re.findall(r"\b(?:have|note|assume|lemma|where|case)\s+([\w']+)", source))
        near = difflib.get_close_matches(name, known, n=1)
        return Refusal(f"`{name}` is no fact of this proof, no rule and no theorem of the library, or it has the wrong number of arguments.",
                       line, inside, (), f"`{near[0]}`, which this file has." if near else
                       "look at the spelling; every theorem of the library is at https://obeliskproofassistant.github.io/MKTD1A/entries.html")
    if "cannot read the" in rest:
        signs = [c for c in dict.fromkeys(source) if c in ASCII_OF_SIGN]
        used = [f"{ASCII_OF_SIGN[c]} for {c}" for c in signs]
        m = re.search(r"cannot read the (formula|class) (.*): (.*)$", rest)
        problem = f"The {m.group(1)} cannot be read: {m.group(3)}." if m else rest
        if signs and "Unexpected character" in rest:
            return Refusal(f"The sign {signs[0]} cannot be used in a .mktd1 file.", line, inside, (), "write " + ", ".join(used) + ".")
        return Refusal(problem, line, inside, (("formula", m.group(2)),) if m else (), "compare it with the signs in NOTATION.txt.")
    if "no premise is left" in rest:
        return Refusal(f"`{what}` has nothing to assume: what is left to show is no implication.", line, inside, (),
                       "remove the `assume`, or `take` the variables of `forall` first.")
    if "no show step" in rest:
        return Refusal("The proof ends without a `show`.", line, inside, (), "end each `proof ... qed` with `show FORMULA by JUSTIFICATION;`.")
    if "no qed" in rest:
        return Refusal("The proof is not closed.", line, inside, (), "write `qed;` after its last step.")
    if "unknown step" in rest:
        return Refusal(rest[0].upper() + rest[1:] + ".", line, inside, (),
                       "a step begins with take, assume, have, note, obtain, cases, parts or show, and ends with a semicolon.")
    return Refusal(rest, line, inside, formulas)


# ---- .mktd3 ----

MKTD3_LABELS = {"Claimed": "expected", "Proved": "found", "Expected": "expected", "Actual": "found", "Left": "first case",
                "Right": "second case", "From": "from", "To": "to"}
# what the checker calls a form of proof, and how it is written in a file
MKTD3_FORMS = {"EFst": "`fst(h)`", "ESnd": "`snd(h)`", "ECase": "`case h of ...`", "EAbort": "`abort(h, ...)`", "ETApp": "`h[a]`",
               "EUnpack": "`unpack h as ...`", "ESym": "`sym(h)`", "ERewrite": "`rewrite(h, ...)`", "ETrans": "`trans(h, k)`"}
MKTD3_NEEDS = {"product/conjunction type": "a proof of P /\\ Q", "sum/disjunction type": "a proof of P \\/ Q",
               "contradiction (_|_)": "a proof of Bot", "universal (TPi) type": "a proof of forall (x:Class). P",
               "existential (TSigma) type": "a proof of exists (x:Class). P", "equality TEq": "a proof of A = B",
               "equality proof as first argument": "a proof of A = B first", "two equalities": "proofs of A = B and B = C"}
MKTD3_WORDS = ("pair fst snd inl inr case of abort dne lem unit refl sym trans rewrite unfold fold compr ext pack unpack in_let "
               "elim_in intro_in let val end Lam fn").split()


def explain_mktd3(message: str, source: str) -> Refusal:
    """`message` is that of ProofExpressionReader: "KIND: what is wrong (line N)", and lines with formulas."""
    text = re.sub(r"^(LexError|ParseError|TypeError): ", "", message.strip())
    place = re.search(r" \(line (\d+)\)$", text)
    line = int(place.group(1)) if place else None
    text = text[:place.start()] if place else text
    first = text.partition("\n")[0]
    formulas = labelled(text, MKTD3_LABELS)
    theorem = re.search(r"(?:theorem|val)\s+([\w'-]+)", source.splitlines()[line - 1]) if line and line <= len(source.splitlines()) else None
    inside = f"theorem {theorem.group(1)}" if theorem else ""

    if "proof type mismatch" in first:
        return Refusal("The proof is correct, but it proves another formula than the theorem states.", line, inside, formulas,
                       "compare the two formulas from left to right; the first difference shows the part of the proof to change.")
    if first.startswith("Type mismatch in"):
        return Refusal("An implication is applied to a proof that is not one of its premise.", line, inside, formulas)
    m = re.match(r"Unbound hypothesis/variable: (\S+)", first)
    if m:
        known = set(MKTD3_WORDS) | set(re.findall(r"(?:\btheorem\s+|\bval\s+|\(\s*)([\w']+)\s*[(:]", source))
        near = difflib.get_close_matches(m.group(1), known - {m.group(1)}, n=1)
        return Refusal(f"`{m.group(1)}` is not known here: no hypothesis, no theorem above it and no word of the language.", line, inside, (),
                       f"`{near[0]}`." if near else "look at the spelling, and whether its theorem stands above this one.")
    m = re.match(r"(E\w+) expects (.*), got: (.*)$", first)
    if m and m.group(1) in MKTD3_FORMS and m.group(2) in MKTD3_NEEDS:
        return Refusal(f"{MKTD3_FORMS[m.group(1)]} needs {MKTD3_NEEDS[m.group(2)]}.", line, inside, (("found", m.group(3)),))
    m = re.match(r"Attempt to apply non-function/implication: (.*)$", first)
    if m:
        return Refusal("Something is applied to an argument, but it proves no implication.", line, inside, (("found", m.group(1)),),
                       "a proof of `forall` takes its class in brackets: `h[a]`.")
    m = re.match(r"Unexpected character: (.*)$", first)
    if m:
        return Refusal(f"The sign {m.group(1)} has no meaning in a .mktd3 file.", line, "", (), "the signs are in the MKTD3 tutorial and in NOTATION.txt.")
    m = re.match(r"Expected (.*), got '?(.*?)'?$", first)
    if m:
        got = re.sub(r"^Ident\((.*)\)$", r"\1", m.group(2))
        end = got == "EOF"
        return Refusal(f"Expected {m.group(1)}, but " + ("the file ends." if end else f"found '{got}'."), line, "", (),
                       "look just before this place for a missing bracket or sign.")
    return Refusal(first, line, inside, formulas)
