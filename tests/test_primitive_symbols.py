"""The primitive symbols of a pedestal are the ones of its syntax article (GOALS_DETAILED.txt, goal 3).

For MKTD1A and MKTD3 three lists are compared, each in both directions: the constructors of the datatypes, the
clauses of the grammar in docs/reference/syntaxes/*_syntax.tex, and the constructors that the article's table names.
MKTD2 has the terms of MKTD3. What a constructor says about a symbol page is the subject of tools/check_symbol_ctors.py.

[WHY] No program can see that "\\neg\\varphi" is TpNeg, so CLAUSES says it, once, by hand. A constructor or a clause that is
added on one side alone then fails here, and whoever adds the pair has compared the two.
"""
import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from check_symbol_ctors import datatypes, strip_comments  # noqa: E402

SYNTAXES = ROOT / "docs/reference/syntaxes"
MKTD1A = ROOT / "program/mktd1/pedestal/typetheory.ML"
MKTD3 = ROOT / "program/mktd3/pedestal/dependent_syntax.ML"

# MKTD1A: datatype -> (the sort on the left of ::=, constructor -> clause)
CLAUSES = {
    "Class_p": (r"E_{\Class}", {
        "CpKappa": r"\{(x{:}A)\mid\varphi\}", "CpEps": r"\varepsilon(x{:}A).\varphi", "CpEpsClass": r"\epsilon(x{:}A).\varphi",
        "CpBinder": r"\mathcal C(x{:}A).\varphi", "CpSymbol": r"f(o_1,\dots,o_k)", "CpEnc": r"\mathsf{Enc}(o)",
        "CpFV": r"\mathsf{FV}(o)", "CpCtxFV": r"\mathsf{CtxFV}(C)"}),
    "Truth_p": (r"E_{\mathsf{Bool}}", {
        "TpBot": r"\bot", "TpTop": r"\top", "TpNeg": r"\neg\varphi", "TpImpl": r"\varphi\to\psi", "TpIff": r"\varphi\leftrightarrow\psi",
        "TpConj": r"\textstyle\bigwedge[\varphi_1,\dots,\varphi_n]", "TpDisj": r"\bigvee[\varphi_1,\dots,\varphi_n]\quad(n\ge0)",
        "TpFora": r"\forall(x{:}A).\varphi", "TpExis": r"\exists(x{:}A).\varphi", "TpBinder": r"\mathcal B(x{:}A).\varphi",
        "TpIn": r"t_1\in t_2", "TpSymbol": r"P(o_1,\dots,o_k)", "TpHolds": r"\Holds(S)", "TpFFI": r"\mathsf{FFI}(o_1,o_2,x)",
        "TpIFV": r"\mathsf{IFV}(x,o)", "TpCtxIFV": r"\mathsf{CtxIFV}(x,C)"}),
    "Huge_Col_p": (r"E_{\Ty}", {
        "OpClass": r"\Class", "OpSet": r"\mathsf{Set}", "OpFamily": r"\mathsf{Family}", "OpSmall": r"\mathsf{small}(a)",
        "OpConstructor": r"\kappa(A_1,\dots,A_k)"}),
    "Stmt_p": (r"E_{\Stmt}", {"ApStmt": r"(T,\ C\vdash u)\qquad(u\in E_{\Fm})"}),
    "Theory_p": (r"E_{\Th}", {"IpTau": r"\T", "IpFau": r"\F\qquad(\text{and variables $\W$ of sort $\Th$})"}),
}
# Placeholders of the printers; the article names them below its table and gives them no clause.
PLACEHOLDERS = {"OpWoInPr", "OpLOST"}

# MKTD3: constructor -> clause
TERMS = {
    "TProp": r"\Prop", "Universe": r"\LargeType{i}", "SmallUniverse": r"\Small{n}", "TNat": r"\Nat", "TSet": r"\Set", "TClass": r"\Class",
    "Var": "x", "Const": "c", "NatLit": r"\underline k", "Succ": r"\mathsf{succ}\,t",
    "Pi": r"\Pi x{:}A.\,B", "Sigma": r"\Sigma x{:}A.\,B", "Id": r"\Id_A(t,u)", "Lam": r"\lambda x{:}A.\,t", "App": r"t\,u",
    "Pair": "(t,u)", "Fst": r"\fst\,t", "Snd": r"\snd\,t", "Refl": r"\refl\,t",
    "Transport": r"\mathsf{transport}(A,P,x,y,e,p)", "NatRec": r"\natrec(P,b_0,s_0,t)",
    "TSum": r"\mathsf{Sum}(A,B)", "InL": r"\mathsf{inl}(A,B,t)", "InR": r"\mathsf{inr}(A,B,t)", "SumRec": r"\mathsf{sumrec}(A,B,P,l,r,t)",
    "TList": r"\mathsf{List}(A)", "Nil": r"\mathsf{nil}(A)", "Cons": r"\mathsf{cons}(A,h,t)", "ListRec": r"\mathsf{listrec}(A,P,b_0,s_0,t)",
    "TTree": r"\mathsf{Tree}(A)", "Leaf": r"\mathsf{leaf}(A,t)", "Branch": r"\mathsf{branch}(A,l,r)", "TreeRec": r"\mathsf{treerec}(A,P,l,b_0,t)",
    "TW": r"\mathsf{W}(A,B)", "Sup": r"\mathsf{sup}(A,B,x_0,s_0)", "WRec": r"\mathsf{wrec}(A,B,P,e,t)",
    "Let": r"\mathsf{let}\ x{:}A = t\ \mathsf{in}\ u",
}


def text(path):
    return path.read_text(encoding="utf-8")


def constructors(source):
    """datatype -> {constructor: type of its argument}"""
    out = {}
    for constructor, places in datatypes(source)[0].items():
        for datatype, argument in places:
            out.setdefault(datatype, {})[constructor] = argument
    return out


def term_constructors(source):
    r"""The constructors of Term. [WHY] Not datatypes(): its datatype ends at "and" or ";", and here the next datatype follows."""
    body = re.search(r"\bdatatype Term =(.*?)\bdatatype\b", strip_comments(source), re.S).group(1)
    return {name: argument or "" for name, argument in re.findall(r"(?:^|\|)\s*(\w+)(?:\s+of\s+([^|]*[^|\s]))?", body)}


def clauses(right):
    r"""The alternatives of the right side of a rule. A \mid inside braces, as in a class, separates nothing."""
    right = re.sub(r"\\\\(\[\w+\])?|&", " ", right)
    out, depth, start = [], 0, 0
    for m in re.finditer(r"\\\{|\\\}|\\mid(?![a-zA-Z])", right):
        if m.group() == r"\mid" and depth == 0:
            out.append(right[start:m.start()])
            start = m.end()
        else:
            depth += {r"\{": 1, r"\}": -1}.get(m.group(), 0)
    return [same(c) for c in [*out, right[start:]] if c.strip()]


def same(latex):
    return re.sub(r"\s+", " ", latex).strip()


def mktd1a_grammar(article):
    r"""sort -> its clauses, from the align* with E_s \ni t ::= ..."""
    block = re.search(r"\\begin\{align\*\}(.*?)\\end\{align\*\}", article[article.index("raw expression grammar}"):], re.S).group(1)
    parts = re.split(r"(E_\{(?:[^{}]|\{[^{}]*\})*\})\\ \\ni\\ [^:]*::=\{\}", block)
    return {sort: clauses(right) for sort, right in zip(parts[1::2], parts[2::2])}


def mktd3_grammar(article):
    start = article.index(r"\begin{definition}[Raw terms of MKTD3]")
    block = article[start:article.index(r"\end{array}", start)]
    return [c for right in re.split(r"[^\\]*& ::= &", block.replace(r"\\[2pt]", r"\\"))[1:] for c in clauses(right) if c not in ("s", "b")]


def table(article, heading):
    start = article.index(r"\midrule", article.index(heading))
    return article[start:article.index(r"\bottomrule", start)]


def differences(name, code, article):
    code, article = list(code), list(article)
    return ([f"{name}: {x} is only in the code" for x in code if x not in article] +
            [f"{name}: {x} is only in the article" for x in article if x not in code] +
            [f"{name}: {x} stands twice in the article" for x in sorted(set(article)) if article.count(x) > 1])


def mktd1a(source, article):
    built, grammar = constructors(source), mktd1a_grammar(article)
    named = re.findall(r"\\code\{(\w+)", table(article, r"\section{Standard ML AST correspondence}").replace(r"\_", "_"))
    for datatype, (sort, pairs) in CLAUSES.items():
        code = [c for c in built[datatype] if c not in PLACEHOLDERS]
        yield from differences(f"{datatype}, constructors", code, pairs)
        yield from differences(f"{datatype}, clauses of {sort}", pairs.values(), grammar[sort])
        prefix = {"Class_p": "Cp", "Truth_p": "Tp"}.get(datatype)
        if prefix:
            yield from differences(f"{datatype}, table", code, [n for n in named if re.match(prefix + "[A-Z]", n)])
    for name in sorted(PLACEHOLDERS):
        if name not in built["Huge_Col_p"] or rf"\code{{{name}}}" not in article:
            yield f"Huge_Col_p: the placeholder {name} is not in the code or not in the article"


def mktd3(source, article):
    built = term_constructors(source)
    yield from differences("Term, constructors", built, TERMS)
    yield from differences("Term, clauses", TERMS.values(), mktd3_grammar(article))
    rows = re.findall(r"\\code\{(\w+)([^}]*)\}", table(article, r"\paragraph{AST constructor table.}"))
    yield from differences("Term, table", built, [name for name, _ in rows])
    for name, arguments in rows:
        said, has = len(arguments.split(",")) if arguments else None, len(built.get(name, "").split("*")) if built.get(name) else 0
        if said is not None and said != has:
            yield f"Term, table: {name} has {has} arguments, the article shows {said}"


class TestPrimitiveSymbols(unittest.TestCase):
    def test_mktd1a(self):
        self.assertEqual(list(mktd1a(text(MKTD1A), text(SYNTAXES / "mktd1_syntax.tex"))), [])

    def test_mktd3(self):
        self.assertEqual(list(mktd3(text(MKTD3), text(SYNTAXES / "mktd3_syntax.tex"))), [])

    def test_a_difference_is_found(self):
        """One symbol more or less, in the code or in the article, is reported."""
        for check, code, article, changes in [
            (mktd1a, text(MKTD1A), text(SYNTAXES / "mktd1_syntax.tex"),
             [("code", "  | TpTop\n", "  | TpTop\n  | TpNew of 'Truth_EXPRESSION\n"), ("code", "  | TpTop\n", ""),
              ("article", r"\bot \mid \top \mid", r"\bot \mid"), ("article", r"\bot \mid \top", r"\bot \mid \top \mid \Diamond\varphi"),
              ("article", r"\code{CpEnc}, ", "")]),
            (mktd3, text(MKTD3), text(SYNTAXES / "mktd3_syntax.tex"),
             [("code", "    | TNat ", "    | TInt | TNat "), ("code", "    | Fst of Term ", ""),
              ("article", r"\mid \fst\,t ", ""), ("article", r"\code{TSum}, ", ""), ("article", r"\code{Pi (x,A,B)}", r"\code{Pi (A,B)}")])]:
            for where, old, new in changes:
                with self.subTest(check=check.__name__, old=old, new=new):
                    texts = {"code": code, "article": article}
                    self.assertIn(old, texts[where])
                    texts[where] = texts[where].replace(old, new, 1)
                    self.assertNotEqual(list(check(texts["code"], texts["article"])), [])


if __name__ == "__main__":
    unittest.main()
