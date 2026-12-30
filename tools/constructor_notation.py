"""Notation in MKTD1A constructor schemata and in pedestal-printed example sequents, and the comments of the rules.

  python3 tools/constructor_notation.py outline FILE

writes the rules and their comments for the outline of MKTD1A (mktd1_outline.ML, pedestal_rules), one item on a line:
the key, a tab, the text. The keys: group (the title of a group), rule (its name), html and text (one line of the row
or, before the first group, of the notes), each html line followed by the text line that says the same.
"""

from html import escape
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
RULES = "docs/reference/proof_constructors.tsv"

# These pages describe the notation of the reference itself. The other targets
# are the site's formal symbol entries.
NOTES = {
    "rule-inference": (
        "Reading an inference rule",
        "Before the sign `⇒` stand the statements that the premises prove. After it stands the statement that the "
        "rule proves. The premises are proofs, and a proof by the rule contains one proof for each of them.",
        "`(𝒲, [φ] ++ Γ ⊢ ψ) ⇒ (𝒲, Γ ⊢ ‹⟦φ⟧ → ⟦ψ⟧›)` is read: from a proof of the first statement the rule makes a "
        "proof of the second statement. The sign `⇒` stands between two statements; the sign `→` is a part of a formula.",
    ),
    "context-operations": (
        "Contexts",
        "A context is a list of formulas. `Γ ++ Δ` is `Γ` concatenated with `Δ`. "
        "`Δ minus φ` is the list `Δ` without the occurrences of the formula `φ`.",
        "If `Γ` is `[φ, ψ]` and `Δ` is `[χ]`, then `Γ ++ Δ` is `[φ, ψ, χ]`.",
    ),
    "schema-letters": (
        "Letters for formulas",
        "A letter such as `φ` is a name of a formula. Where a statement has a place for a formula, the letter stands "
        "alone. Inside a quotation `‹ ›` the sign `⟦φ⟧` inserts the formula that `φ` names. In one instance of a rule "
        "a letter names the same formula at all its occurrences.",
        "If `φ` names the formula `‹x ∈ y›`, then `‹¬⟦φ⟧›` is the formula `‹¬(x ∈ y)›`, and "
        "`(𝒲, [φ] ⊢ φ)` is the statement `(𝒲, [‹x ∈ y›] ⊢ ‹x ∈ y›)`.",
    ),
    "rule-letters": (
        "Other letters of the rules",
        "`n` is a name, that is, a string. `i` and `k` are numbers. `P` is a predicate symbol, or in BinderDef the letter "
        "for the body of a binder. `F` is a class symbol. `ℬ` is a binder. `e` is a formula or a class term. "
        "`stmt(E, p)` is the statement that the proof `p` proves when `Slot(i)` proves the statement `E(i)`. "
        "Outside the body of an alias the list `E` is empty.",
        "`stmt(E, Slot(0))` is the statement `E(0)`.",
    ),
}

GROUPS = {
    "theory-fau": "𝓕 ℱ",
    "theory-tau": "𝓣 𝒯",
    "turnstile-derivability": "⊢ Holds",
    "formula-metavariables": "φ 𝛂 𝛃 𝛄 𝛗 𝛙 𝛘",
    "impl-conn": "→ ⟶ —→", "iff-conn": "↔ ⟷ ←→",
    "neg-conn": "¬", "and-conn": "∧ ⋀", "or-conn": "∨ ⋁",
    "bot-const": "⊥", "top-const": "⊤",
    "forall-binder": "∀", "exists-binder": "∃", "exists-uniq-binder": "∃!",
    "uniq-binder": "!", "eps-binder": "ε", "eps-class-binder": "ϵ",
    "ffi-pred": "FFI", "ifv-pred": "IFV CtxIFV", "enc": "Enc",
    # the sorts
    "type-sort": "Type", "fm-sort": "Fm", "stmt-sort": "Stmt", "ctx-sort": "Ctx", "theory-sort": "Theory",
    "prf-sort": "Prf", "variable-sort": "Variable", "expression-sort": "Expression",
    "class-type": "Class", "set-pred": "set isSet", "universe-pred": "universe isUniverse",
    "class-preuniverse-pred": "class-preuniverse isClassPreuniverse",
    "class-universe-pred": "class-universe isClassUniverse",
    "class-if-then-else": "if then else CIF THEN ELSE FI",
    "let-binder": "let in", "eq-pred": "=", "neq-pred": "≠", "in-pred": "∈", "sub-pred": "⊆",
    "universal-class-const": "V", "omega-const": "ω", "on-const": "ON",
    "power-op": "𝒫", "emptyset-const": "∅", "bigunion-op": "⋃",
    "card-leq-pred": "≼", "card-lt-pred": "< ≺", "card-op": "|",
    # punctuation (comma, dot, parentheses, list brackets) belongs to no symbol (2026-12-09)
    "empty-list-const": "[]",
    "quotation": "‹ ›", "antiquotation": "⟦ ⟧", "metalevel-brackets": "⦃ ⦄",
    "rule-inference": "⇒ and", "context-operations": "++ ; minus", "rule-letters": "ℬ stmt",
}
ROLES = {word: role for role, words in GROUPS.items() for word in words.split()}
ROLES["is equivalent to"] = "iff-conn"
ROLES["S"] = "stmt-sort"
ROLES["Fm₀"] = ROLES["Class₀"] = "glossary:mktd1/object-level"
TOKENS = re.compile(r"is equivalent to|class-preuniverse|class-universe|—→|←→|—{2,}|∃≤1|∃!|\[\]|\+\+|[A-Za-z][A-Za-z0-9_]*[₀-₉ₐ-ₜᵢ₋]*|[^\W\d_][₀-₉ₐ-ₜᵢ₋]+|\s+|.", re.S)
FORMULA_RULES = set("""
    Weakening Weak InCtx Ident Cut MP ImplL ImplR ConjL ConjR DisjR DisjL
    NegL NegR ForaL ExisR ForaR ExisL Omnis Credo InT IffFwd IffBwd IffIntro
""".split()) | {f"A{i}" for i in range(14)}


# Words of the comments, each with the page that explains it: a symbol page, a note above, or an entry of the glossary.
# In the comments of one rule the first word that leads to a page is a link.
WORDS = {
    r"statements?": "stmt-sort", r"formulas?": "fm-sort", r"theor(?:y|ies)": "theory-sort", r"contexts?": "ctx-sort",
    r"variables?": "variable-sort", r"proofs?": "prf-sort", r"class terms?": "expression-sort", r"sorts?": "type-sort",
    r"conjunction": "and-conn", r"disjunction": "or-conn", r"implication": "impl-conn", r"negation": "neg-conn",
    r"derivable": "turnstile-derivability", r"free for": "ffi-pred", r"explicit substitution": "explicit-substitution",
    r"concatenated": "context-operations", r"premises?": "glossary:mktd1/inference-rule",
    r"pedestal": "glossary:mktd1/pedestal", r"object-level|reflective": "glossary:mktd1/object-level",
    r"quotations?|antiquotations?|antiquoted?": "glossary:mktd1/quotation",
    r"unchecked postulate": "glossary:mktd1/postulate", r"definitions?": "glossary:math/definition",
    r"occurs? free|free variables?": "glossary:math/bound-occurrence",
    r"predicate symbol|class symbol": "glossary:mktd1/symbol", r"binders?": "binders",
}


class Rule:
    """A row of docs/reference/proof_constructors.tsv with its comment lines."""

    def __init__(self, stem, title, schema):
        self.stem, self.title, self.schema = stem, title, schema
        self.comment, self.examples = [], []
        self.letters = {}       # letter -> role, from the line that gives the sorts of the letters

    def sorts(self):
        """The line that says of which sort each letter is, if the comment begins with one."""
        first = self.comment[0] if self.comment else ""
        return first if re.match(r"`[^`]* : [^`]*`", first) else None


# the page that a letter leads to, by the last name of its sort; for the other sorts it is the page of that name
LETTERS = {"Fm": "schema-letters", "Fm₀": "schema-letters", "Class₀": "expression-sort"}


def letters_of(line):
    """letter -> role, for a line such as `Γ, Δ : Ctx;  φₖ : Fm`: a letter leads to its sort, a name of a formula to the note about them."""
    found = {}
    for part in ";".join(line.split("`")[1::2]).split(";"):
        names, _, sort = part.partition(" : ")
        known = [w for w in re.findall(r"\w+", sort) if w in ROLES]
        for name in map(str.strip, names.split(",")):
            if known and re.fullmatch(r"\w[₀-₉ₐ-ₜᵢ₋]*", name) and name not in "𝛗𝛂𝛃":
                found.setdefault(name, LETTERS.get(known[-1], ROLES[known[-1]]))
    return found


def read_rules():
    """(notes before the first group, [(title of the group, [Rule])]) of the file RULES, whose head explains the format."""
    notes, groups = [], []
    for number, line in enumerate((ROOT / RULES).read_text(encoding="utf-8").splitlines(), 1):
        if line.startswith("# = "):
            groups.append((line[4:], []))
        elif line.startswith("#") or not line:
            continue
        elif line.startswith("\t") and not groups:
            notes.append(line[1:])
        elif line.startswith("\t") and groups[-1][1]:
            rule = groups[-1][1][-1]
            example = re.match(r"Example: ", line[1:])
            if rule.examples and not example:
                raise ValueError(f"{RULES}:{number}: a sentence after the example")
            (rule.examples if example else rule.comment).append(line[1 + (example.end() if example else 0):])
        elif groups and line.count("\t") == 2:
            groups[-1][1].append(Rule(*line.split("\t")))
        else:
            raise ValueError(f"{RULES}:{number}: not a row, a comment line or a group")
    for rule in (r for _, rules in groups for r in rules):
        if not rule.comment:
            raise ValueError(f"{RULES}: {rule.stem} has no comment")
        rule.letters = letters_of(rule.sorts() or "")
    return notes, groups


RULE_NOTES, RULE_GROUPS = read_rules()
RULE = {rule.stem: rule for _, rules in RULE_GROUPS for rule in rules}
WORD = re.compile(r"\b(?:" + "|".join(sorted(RULE, key=len, reverse=True)) + "|" +
                  "|".join(f"(?:{w})" for w in sorted(WORDS, key=len, reverse=True)) + r")\b|\[site:[^]|]*\|[^]]*\]")
# [WHY] A link to a glossary entry that does not exist would lead to the top of a page, and no link check would see it.
_glossary = set(re.findall(r"^@ (\S+) \|", (ROOT / "docs/reference/glossary.txt").read_text(encoding="utf-8"), re.M))
if missing := {w.split(":")[1] for w in WORDS.values() if w.startswith("glossary:")} - _glossary:
    raise ValueError(f"constructor_notation.WORDS: not in the glossary: {missing}")


# Populated from the symbol index when generating a site.
mktd1_symbol_files = {}

# From a page to the top of the pages of MKTD1A: of a rule page, and of the outline.
FROM_PROOFS, FROM_OUTLINE = "../", ""


def href(role, root=FROM_PROOFS):
    proofs = "" if root == FROM_PROOFS else "proofs/"
    if role in NOTES:
        return f"{proofs}notation_{role}.html"
    if role.startswith("rule:"):
        return f"{proofs}rule_P{role[5:]}_prf.html"
    if role.startswith("glossary:"):
        part, entry = role[9:].split("/")
        return f"{root}glossary/{part}.html#{entry}"
    return root + "symbols/" + mktd1_symbol_files.get(role, f"{role}.html")


def formula(text, stem="", *, printed=False, root=FROM_PROOFS):
    """Render plain text. Pedestal examples and authored schemata use different alphabets."""
    roles = {}
    letters = {} if printed or stem not in RULE else RULE[stem].letters

    def mark(match, group, role):
        roles[match.start(group)] = role

    # Identify *occurrences* of overloaded delimiters before linking the tokens.
    for m in re.finditer(r"(\{)\s*⦃?\w+⦄?\s*(\|)", text):
        mark(m, 1, "class-comprehension")
        mark(m, 2, "class-comprehension")
    for m in re.finditer(r"(\[)\s*\w+\s*/\s*\w+\s*(\])", text):
        mark(m, 1, "implicit-substitution")
        mark(m, 2, "implicit-substitution")
    for m in re.finditer(r"(\()(\|)[^|()]+/[^|()]+(\|)(\))", text):
        for group in range(1, 5):
            mark(m, group, "explicit-substitution")
    for m in re.finditer(r"⟦(?=CIF\b)|(?<=FI)⟧", text):
        roles[m.start()] = "class-if-then-else"
    for m in re.finditer(r"\blet\s+⦃?\w+⦄?\s*(=)", text):
        mark(m, 1, "let-binder")

    braces = []
    parts = []
    for m in TOKENS.finditer(text):
        token = m[0]
        role = roles.get(m.start(), ROLES.get(token))
        if token == "{":
            role = role or ("upair-op" if re.match(r"\s*\w+\s*,", text[m.end():]) else "singleton-op")
            braces.append(role)
        elif token == "}" and braces:
            role = braces.pop()
        elif token.startswith("——"):
            role = "rule-inference"
        elif not role and not printed and token in RULE:
            role = "rule:" + token
        elif not role and re.fullmatch(r"[A-Za-z]|dg\d+", token):
            role = "variables" if printed or not letters else "rule-letters"
        if not printed and (stem in FORMULA_RULES or stem in NOTES):
            if token in {"φ", "ψ", "χ"}:
                role = "schema-letters"
            elif token in {"Γ", "Δ"}:
                role = "ctx-sort"
        if printed and token in {"S", "T"}:
            role = "variables"
        if not printed and token == ";":        # here it stands between the letters of different sorts
            role = None
        if token in letters and m.start() not in roles:
            role = letters[token]
        elif m.start() not in roles and re.fullmatch(r"\w[₀-₉ₐ-ₜᵢ₋]+", token):    # φₖ, in the sorts φ₁, …, φₙ
            role = next((r for x, r in letters.items() if len(x) > 1 and x[0] == token[0]), role)
        label = escape(token)
        parts.append(f'<a class="sym-link" href="{href(role, root)}">{label}</a>' if role else label)
    return "".join(parts)


def prose(text, linked, root):
    """The words of WORDS and the names of rules as links. linked: the pages that the comments of this rule lead to already."""
    out, start = [], 0
    for m in WORD.finditer(text):
        word = m[0]
        if word.startswith("[site:"):
            address, label = word[6:-1].split("|")
            link = f'<a href="{root}../{escape(address)}">{escape(label)}</a>'
        else:
            role = "rule:" + word if word in RULE else next(r for w, r in WORDS.items() if re.fullmatch(w, word))
            if role in linked:
                continue
            linked.add(role)
            link = f'<a href="{href(role, root)}">{escape(word)}</a>'
        out += [escape(text[start:m.start()]), link]
        start = m.end()
    return "".join(out) + escape(text[start:])


def inline(text, stem, *, linked=None, root=FROM_PROOFS):
    """Backticks in authored explanations mark mathematical spans within prose."""
    linked = set() if linked is None else linked
    return "".join(f'<span class="formula">{formula(s, stem, root=root)}</span>' if i % 2 else prose(s, linked, root)
                   for i, s in enumerate(text.split("`")))


def schema_lines(schema):
    """A rule with several forms has one on each line."""
    return re.split(r" (?=or \()", schema)


def outline():
    """The lines (key, text) that the head of this file describes. The outline shows the axioms at another place."""
    def comment(line, stem, linked):
        yield "html", '<span class="ol-comment"># ' + inline(line, stem, linked=linked, root=FROM_OUTLINE) + "</span>"
        yield "text", "# " + re.sub(r"\[site:[^]|]*\|([^]]*)\]", r"\1", line.replace("`", ""))

    linked = set()
    for line in RULE_NOTES:
        yield from comment(line, "", linked)
    for title, rules in RULE_GROUPS:
        if title == "Axioms":
            continue
        yield "group", title
        for rule in rules:
            yield "rule", rule.stem
            for line in schema_lines(rule.schema):
                yield "html", formula(line, rule.stem, root=FROM_OUTLINE)
                yield "text", line
            linked = set()
            for line in rule.comment + ["Example: " + e for e in rule.examples]:
                yield from comment(line, rule.stem, linked)


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] != "outline":
        raise SystemExit(__doc__)
    Path(sys.argv[2]).write_text("".join(f"{key}\t{text}\n" for key, text in outline()), encoding="utf-8")
