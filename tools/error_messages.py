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
    known: tuple = ()           # (name, formula) of the facts that the step can use
    to_show: str = ""           # what is left to show there


MOST_FACTS = 12                 # so many known facts are shown, the latest ones


# The signs of the site and how a .mktd1 file writes them (NOTATION.txt).
ASCII_OF_SIGN = {"∈": "in", "⊆": "c=", "∧": "/\\", "∨": "\\/", "¬": "~", "∀": "forall", "∃": "exists", "⟶": "-->",
                 "→": "-->", "⟷": "<-->", "↔": "<-->", "⊥": "Bot", "∪": "u+", "∅": "0"}


def shown(file: str, refusal: Refusal) -> str:
    place = "".join([f", line {refusal.line}" if refusal.line else "", f", in the {refusal.inside}" if refusal.inside else ""])
    width = max((len(label) for label, _ in refusal.formulas), default=0)
    lines = [f"[FAIL] '{file}'{place}:", f"  {refusal.problem}"]
    lines += [f"    {label:<{width}}  {formula}" for label, formula in refusal.formulas]
    if refusal.advice:
        lines.append(f"  Try: {refusal.advice}")
    lines += situation(refusal.known, refusal.to_show)
    return "\n".join(lines)


def situation(known: tuple, to_show: str) -> list:
    """The lines that say what a step can use, and what is left to show."""
    lines = []
    if known:
        left_out = len(known) - MOST_FACTS
        lines.append("  Known at this step" + (f" (and {left_out} earlier facts):" if left_out > 0 else ":"))
        width = max(len(name) for name, _ in known[-MOST_FACTS:])
        lines += [f"    {name:<{width}} : {formula}" for name, formula in known[-MOST_FACTS:]]
    if to_show:
        lines.append(f"  Left to show: {to_show}")
    return lines


def line_of(source: str, position: int) -> int:
    return source.count("\n", 0, position) + 1


def labelled(message: str, labels: dict) -> tuple:
    """The lines "  label: formula" of a message, with the names that `labels` gives them."""
    found = [(labels[m.group(1)], m.group(2).strip()) for m in re.finditer(r"^ *(\w+): +(.*)$", message, re.M) if m.group(1) in labels]
    return tuple(found)


# ---- .mktd1 ----

def mktd1_place(source: str, lemma: str, steps: list) -> Optional[int]:
    """The line of a step inside a lemma, each step of `steps` inside the one before; or the line up to which the way is
    clear, if several steps begin alike."""
    # [WHY] The reader works on the text without its comments and lines; the step is found again by its first words.
    head = re.search(rf"^[ \t]*(?:lemma|rule|definition)\s+{re.escape(lemma)}\b", source, re.M)
    if not head:
        return None
    end = re.compile(r"^[ \t]*(?:lemma|rule|definition|section|abbrevTerm|abbrevFm)\s", re.M).search(source, head.end())
    position, stop = head.end(), end.start() if end else len(source)
    place = head.start()
    for step in steps:
        between = r"\s[^;]*?\bwhere\s+" if step.startswith("obtain ") else r"\s+"    # "obtain x where NAME"
        # up to the ":" or "=" that follows the name of a fact, so that "have r" does not find "have r1"
        found = [m for m in re.finditer(r"\b" + between.join(map(re.escape, step.split())) + r"(?![\w'])", source[position:stop])]
        if len(found) != 1:
            break
        place = position + found[0].start()
        position += found[0].end()
        # the block of this step: from its "proof" to the matching "qed"
        depth, block_end = 0, stop
        for word in re.finditer(r"\b(proof|qed)\b|;", source[position:stop]):
            if word.group() == ";" and depth == 0:
                block_end = position + word.start()
                break
            depth += {"proof": 1, "qed": -1}.get(word.group(), 0)
            if word.group() == "qed" and depth == 0:
                block_end = position + word.start()
                break
        stop = block_end
    return line_of(source, place)


def plain(message: str) -> str:
    """A message of the pedestal without the codes of its colours, also where exnMessage has written them as text."""
    for _ in range(2):
        message = re.sub(r"\x1b\[[0-9;]*m|\\\^\[\[[0-9;]*m|\\027\[[0-9;]*m", "", message)
        message = re.sub(r"(?:\\[12]\d\d)+", lambda m: bytes(int(b) for b in m.group()[1:].split("\\")).decode("utf-8", "replace"), message)
    return re.sub(r"\\n", "\n", message).replace("\\\\", "\\")


def mktd1_mention(source: str, lemma: str, text: str) -> Optional[int]:
    """The only line of a lemma that contains `text` as a whole word, for a message that names no step."""
    first = mktd1_place(source, lemma, [])
    lines = source.splitlines()[first - 1:] if first else []
    following = [n for n, line in enumerate(lines) if n and re.match(r"[ \t]*(?:lemma|rule|definition|section|abbrevTerm|abbrevFm)\s", line)]
    lines = lines[:following[0]] if following else lines
    found = [n for n, line in enumerate(lines, first or 0) if re.search(rf"(?<![\w']){re.escape(text)}(?![\w'])", line)]
    return found[0] if len(found) == 1 else None


# what a function of the pedestal or the library says when a fact has the wrong form -> the form that it needs
MKTD1_NEEDS = {"and_elim": "P /\\ Q", "dest_and": "P /\\ Q", "dest_or": "P \\/ Q", "dest_sub": "A c= B", "dest_in": "x in A", "dest_neg": "~ P",
               "dest_ex": "exists x. P", "inst: alert": "forall x. P", "expected an equation": "A = B", "dest_iff": "P <--> Q",
               "subI: expected": "forall v. v in X --> v in Y", "dest_eq": "A = B", "dest_impl": "P --> Q", "dest_fora": "forall x. P",
               "kappa_iff": "a class {y | P} as first argument"}

# a word of the language -> how it is written; J, K stand for facts
MKTD1_FORMS = {
    "andI": "andI J K", "andE1": "andE1 J, where J proves P /\\ Q", "andE2": "andE2 J, where J proves P /\\ Q",
    "orI1": "orI1 J", "orI2": "orI2 J", "iff": "iff J K, where J proves P --> Q and K proves Q --> P",
    "fwd": "fwd J K, where J proves P <--> Q and K proves P", "bwd": "bwd J K, where J proves P <--> Q and K proves Q",
    "negI": "negI J, where J proves P --> Bot", "negE": "negE J K, where J proves ~ P and K proves P", "botE": "botE J, where J proves Bot",
    "exI": "exI [t] J, where J proves the formula for t", "subE": "subE J K, where J proves A c= B and K proves x in A",
    "subI": "subI J, where J proves forall v. v in X --> v in Y", "eqI": "eqI J K, where J proves A c= B and K proves B c= A",
    "eqSym": "eqSym J, where J proves A = B", "eqTrans": "eqTrans J K, where J proves A = B and K proves B = C", "refl": "refl [t]",
    "rewrite": "rewrite [h] J, where h proves A = B", "compr": "compr [{y | P}] [t]", "inst": "inst J [t], where J proves forall x. P",
    "if_true": "if_true {P} [A, B]; it proves P --> (CIF P THEN A ELSE B FI) = A",
    "if_false": "if_false {P} [A, B]; it proves ~ P --> (CIF P THEN A ELSE B FI) = B", "in_set": "in_set J, where J proves x in A",
    "unfold": "unfold DEFINITION [t]", "elem": "elem DEFINITION [t] [z]", "top": "top"}


def explain_mktd1(message: str, path: str, source: str) -> Refusal:
    """`message` is that of Mktd1Reader.Mktd1Error: "PATH: LEMMA: STEP: what is wrong", and lines with formulas; after them
    those of Mktd1Reader.placeText, with what is known and what is left to show."""
    text = plain(message)
    known = tuple(re.findall(r"^  known ([^\s:]+): (.*)$", text, re.M))
    to_show = re.search(r"^  to show: (.*)$", text, re.M)
    return explain_mktd1_step(message, path, source, [name for name, _ in known])._replace(known=known, to_show=to_show.group(1) if to_show else "")


def explain_mktd1_step(message: str, path: str, source: str, facts: list) -> Refusal:
    text = plain(message.removeprefix(path + ": "))
    first = text.partition("\n")[0]
    m = re.match(r"([^\s,:]+)((?:, \w+ [\w']+)*): (.*)", first)
    known = m and re.search(rf"^[ \t]*(?:lemma|rule|definition)\s+{re.escape(m.group(1))}\b", source, re.M)
    lemma, around, rest = (m.group(1), m.group(2).split(", ")[1:], m.group(3)) if known else ("", [], first)
    step = re.match(r"((?:have|note|obtain|assume) [\w']+|show|cases)\b", rest)
    what = step.group(1) if step else ""
    line = mktd1_place(source, lemma, around + [what] * bool(what)) if lemma else None
    inside = f"lemma {lemma}" if lemma else ""
    formulas = labelled(text, {"expected": "expected", "found": "found", "rule": "the rule", "fact": "the fact"})

    if lemma and not what:
        # "RULE: what is wrong" or "RULE J: what is wrong", without the step
        line = mktd1_mention(source, lemma, re.split(r"[\s:]", rest)[0]) or line

    if "the justification proves another formula" in rest:
        return Refusal(f"The step `{what}` states one formula, but its justification proves another.", line, inside, formulas,
                       "a justification for the expected formula, or state the formula that was found.")
    if "the steps prove another statement" in rest:
        return Refusal("The steps are correct, but together they prove another statement than the lemma.", line, inside, formulas,
                       "compare `take`, `assume` and the last `show` with the statement, from left to right. In one block every `take` "
                       "stands before every `assume`; a `forall` after an implication gets a block of its own, `have k : FORMULA proof`.")
    m = re.search(r"MP: the antecedent (.*) is different from the formula ‹(.*)› of the first premise", rest)
    if m:
        needed, given = (re.sub(r"\[([^\]@]+)@[^\]]*\]", r"\1", formula) for formula in m.groups())
        return Refusal(f"In the justification of `{what}`, an implication or inclusion is used with a fact that is not its premise.", line, inside,
                       (("expected", needed), ("found", given)), "look which fact gives the expected formula; often two names are exchanged.")
    rule = dict(formulas).get("the rule", "")
    if "the rule does not apply to this fact" in rest and "-->" not in rule:
        return Refusal("A fact is applied to another fact, but it is no implication.", line, inside, formulas,
                       "`h k` needs an h that proves P --> Q, and `fwd h k` an h that proves P <--> Q.")
    if "the rule does not apply to this fact" in rest:
        return Refusal("A rule is used with a fact that is not its premise.", line, inside, formulas,
                       "give a fact that is the premise, the part to the left of the first `-->`. A name of a bound variable counts, too.")
    if "ExisL: a free variable chosen" in rest:
        return Refusal(f"The variable of `{what}` is not new: it stands in the formula to show or in an assumption.", line, inside, (),
                       "take another letter after `obtain`; what is shown at the end must not contain it.")
    if "ForaR: a free variable chosen" in rest:
        return Refusal("A variable of `take` is not new: it stands in an assumption.", line, inside, (), "take another letter.")
    if "without a formula: the statement does not give it" in rest:
        return Refusal(f"`{what or rest.split(' without')[0]}` has no formula, and the statement does not say which one is meant.", line, inside, (),
                       "write it, as in `assume h : FORMULA;` or `show FORMULA by J;`. An `assume` needs an implication that is left to show.")
    m = re.search(r"without \{phi\}: the formula to show is no (existential|disjunction)", rest)
    if m:
        return Refusal(f"What is to be shown here is no {'`exists`' if m.group(1) == 'existential' else 'disjunction P \\/ Q'}, so this rule cannot prove it.",
                       line, inside, (), "`have k : FORMULA by ...` states the formula that the rule shall prove.")
    m = re.match(r"parts: no parts of (.*)$", rest)
    if m:
        return Refusal("`parts` cannot split what is left to show.", line, inside, (("found", m.group(1)),),
                       "it splits P <--> Q, A = B, A c= B and P /\\ Q.")
    m = re.match(r"no definition (\S+)", rest)
    if m:
        return Refusal(f"There is no definition `{m.group(1)}`.", line, inside, (), "`unfold` takes the name of the definition, not its sign.")
    m = re.match(r"expected '(:|by)' in (.*)$", rest)
    if m:
        return Refusal(f"A `{m.group(1)}` is missing.", line, inside, (("found", m.group(2)),), "a step has the form `have k : FORMULA by J;`.")
    if "already names another statement" in rest:
        return Refusal("A theorem with this name exists already, and it says something else.", line, inside, (), "choose another name.")
    m = re.match(r"Symbol/definition '(.*)' is already registered|.*[Ss]ymbol '(.*)' (?:of '.*' )?is already defined", rest)
    if m:
        return Refusal(f"`{m.group(1) or m.group(2)}` is defined already.", line, inside, (), "choose another name.")
    if "RHS contains free variable" in rest:
        return Refusal("The right side of the definition contains a variable that is no parameter.", line, inside, (),
                       "name it in the parentheses after the name of the definition.")
    word = rest.split()[0] if rest.split() else ""
    if word in MKTD1_FORMS and (rest == word or rest[len(word):].lstrip()[:1] in ("[", "{", "D")):
        return Refusal(f"`{word}` stands here with other arguments than it needs.", line, inside, (("write", MKTD1_FORMS[word]),))
    needs = next((form for sign, form in MKTD1_NEEDS.items() if sign in rest), "")
    if needs:
        justification = re.search(r"^show (?:.* )?by (.*?): ", rest)
        used = (("rule used", justification.group(1)),) if justification else ()
        first_word = re.search(r" by \(?([\w']+)", rest)
        if first_word and first_word.group(1) in MKTD1_FORMS:
            return Refusal("A rule is used with a fact of another form than it needs.", line, inside,
                           used + (("needs a fact", needs), ("write", MKTD1_FORMS[first_word.group(1)])))
        return Refusal("A rule is used with a fact of another form than it needs.", line, inside, used + (("needs a fact", needs),),
                       "the table of the rules is in the MKTD1A tutorial, docs/explain/tutorials/mktd1_proofs_tutorial.pdf, section 7.")
    m = re.search(r"unknown justification (\S+)", rest)
    if m:
        name = m.group(1)
        if name in MKTD1_FORMS:
            return Refusal(f"`{name}` stands here with other arguments than it needs.", mktd1_mention(source, lemma, name) or line, inside,
                           (("write", MKTD1_FORMS[name]),), "facts that are made by a rule stand in parentheses: `negE h (andE1 k)`.")
        line = mktd1_mention(source, lemma, name) or line
        known = set(facts) | set(re.findall(r"\b(?:have|note|assume|lemma|where|case)\s+([\w']+)", source))
        near = difflib.get_close_matches(name, known, n=1)
        return Refusal(f"`{name}` is no fact of this proof, no rule and no theorem of the library, or it has the wrong number of arguments.",
                       line, inside, (), f"`{near[0]}`, which this file has." if near else
                       "look at the spelling; every theorem of the library is at https://obeliskproofassistant.github.io/MKTD1A/entries.html")
    if "cannot read the" in rest:
        # the name of a sign in a comment does no harm
        signs = [c for c in dict.fromkeys(re.sub(r"^\s*#.*", "", source, flags=re.M)) if c in ASCII_OF_SIGN]
        used = [f"{ASCII_OF_SIGN[c]} for {c}" for c in signs]
        m = re.search(r"cannot read the (formula|class) (.*?): (Unexpected .*|.*)$", rest)
        problem = f"The {m.group(1)} cannot be read: {m.group(3)}." if m else rest
        extra = re.search(r"Unconsumed token after \S+: (?:IDENT\((.*)\)|(.*?))\.?$", problem)
        if extra:
            problem = (f"The {m.group(1)} cannot be read: it could end before `{extra.group(1) or extra.group(2)}`, "
                       "and there is no sign between them.")
        quoted = re.search(re.escape(m.group(2)), source) if m else None
        line = line_of(source, quoted.start()) if quoted else line
        if signs and "Unexpected character" in rest:
            return Refusal(f"The sign {signs[0]} cannot be used in a .mktd1 file.", line, inside, (), "write " + ", ".join(used) + ".")
        return Refusal(problem, line, inside, (("formula", m.group(2)),) if m else (), "compare it with the signs in NOTATION.txt.")
    m = re.match(r"cases: no disjunction, (.*)", rest)
    if m:
        return Refusal("`cases` needs a fact P \\/ Q.", line, inside, (("found", m.group(1)),))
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
    # what an exception of the pedestal says, without the name of the exception
    return Refusal(re.sub(r"\b\w+(?:Err|Error|Exn) \"(.*)\"$", r"\1", rest), line, inside, formulas)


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
