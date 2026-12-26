"""Notation in MKTD1 constructor schemata and in pedestal-printed example sequents."""

from html import escape
import re


# These pages describe the notation of the reference itself. The other targets
# are the site's formal symbol entries.
NOTES = {
    "rule-inference": (
        "Reading an inference rule",
        "Before the sign `⇒` stand the statements that the premises prove. After it stands the statement that the "
        "rule proves. The premises are proofs, and a proof by the rule contains one proof for each of them.",
        "`(𝒲, [A] ++ C ⊢ B) ⇒ (𝒲, C ⊢ ‹⟦A⟧ → ⟦B⟧›)` is read: from a proof of the first statement the rule makes a "
        "proof of the second statement. The sign `⇒` stands between two statements; the sign `→` is a part of a formula.",
    ),
    "context-operations": (
        "Contexts",
        "A context is a list of formulas. `C ++ D` is the list that has the formulas of `C`, followed by the "
        "formulas of `D`. `D minus A` is the list `D` without the occurrences of the formula `A`.",
        "If `C` is `[P, Q]` and `D` is `[R]`, then `C ++ D` is `[P, Q, R]`.",
    ),
    "schema-letters": (
        "Letters for formulas",
        "A letter such as `A` is a name of a formula. Where a statement has a place for a formula, the letter stands "
        "alone. Inside a quotation `‹ ›` the sign `⟦A⟧` inserts the formula that `A` names. In one instance of a rule "
        "a letter names the same formula at all its occurrences.",
        "If `A` names the formula `‹x ∈ y›`, then `‹¬⟦A⟧›` is the formula `‹¬(x ∈ y)›`, and "
        "`(𝒲, [A] ⊢ A)` is the statement `(𝒲, [‹x ∈ y›] ⊢ ‹x ∈ y›)`.",
    ),
}

GROUPS = {
    "stmt-sort": "S",
    "theory-fau": "𝓕 ℱ",
    "theory-tau": "𝓣 𝒯",
    "turnstile-derivability": "⊢ Holds",
    "formula-metavariables": "φ 𝛂 𝛃",
    "impl-conn": "→ ⟶ —→", "iff-conn": "↔ ⟷ ←→",
    "neg-conn": "¬", "and-conn": "∧", "or-conn": "∨",
    "bot-const": "⊥", "top-const": "⊤",
    "forall-binder": "∀", "exists-binder": "∃", "exists-uniq-binder": "∃!",
    "uniq-binder": "!", "eps-binder": "ε",
    "class-type": "Class", "set-pred": "set isSet", "universe-pred": "universe isUniverse",
    "class-preuniverse-pred": "class-preuniverse isClassPreuniverse",
    "class-universe-pred": "class-universe isClassUniverse",
    "class-if-then-else": "if then else Cif THEN ELSE FI",
    "let-binder": "let in", "eq-pred": "=", "in-pred": "∈", "sub-pred": "⊆",
    "universal-class-const": "V", "omega-const": "ω", "on-const": "ON",
    "power-op": "𝒫", "emptyset-const": "∅", "bigunion-op": "⋃",
    "card-leq-pred": "≼", "card-lt-pred": "< ≺", "card-op": "|",
    # punctuation (comma, dot, parentheses, list brackets) belongs to no symbol (2026-12-09)
    "empty-list-const": "[]",
    "quotation": "‹ ›", "antiquotation": "⟦ ⟧",
    "rule-inference": "⇒ and", "context-operations": "++ ; minus",
}
ROLES = {word: role for role, words in GROUPS.items() for word in words.split()}
ROLES["is equivalent to"] = "iff-conn"
TOKENS = re.compile(r"is equivalent to|class-preuniverse|class-universe|—→|←→|—{2,}|∃≤1|∃!|\[\]|\+\+|[A-Za-z][A-Za-z0-9_]*|\s+|.", re.S)
FORMULA_RULES = set("""
    Weakening Weak InCtx Ident Cut MP ImplL ImplR And1L And2L AndR Or1R Or2R OrL
    NegL NegR ForaL ExisR ForaR ExisL Omnis Credo InT IffFwd IffBwd IffIntro
""".split()) | {f"A{i}" for i in range(14)}


# Populated from the symbol index when generating a site.
mktd1_symbol_files = {}


def href(role):
    return f"notation_{role}.html" if role in NOTES else "../symbols/" + mktd1_symbol_files.get(role, f"{role}.html")


def formula(text, stem="", *, printed=False):
    """Render plain text. Pedestal examples and authored schemata use different alphabets."""
    roles = {}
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
    for m in re.finditer(r"⟦(?=Cif\b)|(?<=FI)⟧", text):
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
        elif not role and re.fullmatch(r"[A-Za-z]|dg\d+", token):
            role = ("schema-letters" if not printed and stem in FORMULA_RULES and token in "ABCPQR"
                    else "variables")
        if not printed and token in {"C", "D"} and (stem in FORMULA_RULES or stem in NOTES):
            role = "ctx-sort"
        if printed and token in {"S", "T"}:
            role = "variables"
        label = escape(token)
        parts.append(f'<a class="sym-link" href="{href(role)}">{label}</a>' if role else label)
    return "".join(parts)


def inline(text, stem):
    """Backticks in authored explanations mark mathematical spans within prose."""
    return "".join(formula(s, stem) if i % 2 else escape(s)
                   for i, s in enumerate(text.split("`")))
