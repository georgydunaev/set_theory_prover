"""The second input of tools/theory_factory.py: a category given by a theory file (.obt) with proofs of its laws, finite or not.

The file declares, with these names and these arguments:

  Ob, Hom a b, ident a, comp a b c g f        the objects, the arrows a -> b, the identities, g after f
  left_id a b f, right_id a b f, assoc a b c d h g f      the laws: ident f = f, f ident = f, (h g) f = h (g f)
  terminal, to_terminal a, terminal_unique a f            optional: a terminal object, the arrow to it, and that it is the only one

The written file uses it. The type checker accepts the written file only if the proofs prove these laws: its theorems holds_...
follow from them.
[WHY] A proof counts only if nothing in it is assumed: axioms, constants without a rule, functions that miss a case or are not
known to end are refused, in the file and in every file that it uses outside of std/, and so are types with a constructor
for another type. The other rules of the types that the file declares
(Type blocks) are assumed; the comment of the written file names these types.
"""
import json
import os
import re
import subprocess
import textwrap
from dataclasses import dataclass

from theory_files import Files, UseError

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STD = os.path.join(REPO, "program", "obt", "std")
NEEDED = ("Ob", "Hom", "ident", "comp", "left_id", "right_id", "assoc")
TERMINAL = ("terminal", "to_terminal", "terminal_unique")
BLOCK = re.compile(r"^\s*(Type|Const|Axm|Schema|Thm|abbrevType|abbrevFm|abbrevTerm|abbrevPrf)\s+([A-Za-z][A-Za-z0-9_']*)", re.M)


class NotProved(Exception):
    """The file does not give a category with proofs; the message is for its author."""


def obelisk(command, path):
    done = subprocess.run([os.path.join(REPO, "obelisk"), command, path, "--json"], capture_output=True, text=True, check=False)
    try:
        return json.loads(done.stdout)
    except ValueError as e:
        raise NotProved((done.stderr or done.stdout).strip() or f"./obelisk {command} gave no answer") from e


def blocks_of(text):
    return [(kind, name) for kind, name in BLOCK.findall(re.sub(r"#.*", "", text))]


def result_type(statement):
    """The first symbol of the type T in a rule `premises |- t : T`."""
    words, depth, at = re.findall(r"[()]|[^\s()]+", statement), 0, None
    for i, word in enumerate(words):
        depth += (word == "(") - (word == ")")
        if word == ":" and depth == 0:
            at = i
    return next((w for w in words[(at if at is not None else len(words)) + 1:] if w != "("), None)


def foreign_constructors(text):
    """(block, type) for each introduction rule of a Type block that gives an element of another type.
    [WHY] The type checker allows it, but a rule such as `trick : Empty` would prove every law. The type checker does not look at
    the line breaks either, so a block may stand on one line (GitHub #351)."""
    for name, body in re.findall(r"(?<![^\s;])Type\s+([^\s();]+)(.*?)(?<![^\s;])End\s*;", re.sub(r"#.*", "", text), re.S):
        for section in re.findall(r"\bIntroduction\b(.*?)(?=\b(?:Formation|Introduction|Elimination|Computation|Uniqueness)\b|\Z)", body, re.S):
            for statement in section.split(";"):
                if statement.strip() and result_type(statement) != name:
                    yield name, result_type(statement)


def look(path):
    """(the names that the file and the files it uses declare, the types they declare), or a refusal."""
    files = Files()
    try:
        order = files.closure(path)
    except UseError as e:
        raise NotProved(str(e)) from e
    std = os.path.realpath(STD) + os.sep
    own = [p for p in order if not p.startswith(std)]
    names, types = set(), []
    for file in own:
        shown = os.path.basename(file)
        checked = obelisk("compile", file)
        wrong = [f"{b['block']}: {b['problem']}" for b in checked["blocks"] if b["problem"]]
        if wrong or checked["status"] != "PASS":
            raise NotProved(f"the type checker rejects {shown}: " + "; ".join(wrong)[:600])
        axioms = [b["block"] for b in checked["blocks"] if b["part"] == "Axiom"]
        if axioms:
            raise NotProved(f"{shown} has axioms, so its laws are not proved: {', '.join(axioms)}")
        for block, other in foreign_constructors(files.texts[file]):
            raise NotProved(f"{shown}: the type {block} gives an element of {other}, so its rules can prove anything")
        for f in obelisk("termination", file)["functions"]:
            if f["answer"] != "terminates":
                raise NotProved(f"{shown}: the function {f['function']} is not known to end ({f['answer']}: {f['reason'] or 'no computation rule'})")
            if f["missing_case"]:
                raise NotProved(f"{shown}: the function {f['function']} has no rule for {f['missing_case']}")
        for kind, name in blocks_of(files.texts[file]):
            names.add(name)
            if kind == "Type":
                types.append(name)
    return names, types


THEORY = '''
# ==== why the rules hold ====
# The model: y(c) has the arrows d -> c at the stage d, and (act a b f x) is the arrow f after x. Each theorem is a rule below, read
# in the model at a stage d; its proof uses a law of the category.

Schema holds_ident (a : Ob) (d : Ob) (x : (Hom d a)) : (Id (Hom d a) (comp d a a (ident a) x) x)
  := (left_id d a x) ;
Schema holds_comp (a : Ob) (b : Ob) (c : Ob) (g : (Hom b c)) (f : (Hom a b)) (d : Ob) (x : (Hom d a))
  : (Id (Hom d c) (comp d b c g (comp d a b f x)) (comp d a c (comp a b c g f) x))
  := (sym (Hom d c) (comp d a c (comp a b c g f) x) (comp d b c g (comp d a b f x)) (assoc d a b c g f x)) ;
# (act a b f _) is a map of presheaves
Schema holds_natural (a : Ob) (b : Ob) (f : (Hom a b)) (d : Ob) (e : Ob) (k : (Hom e d)) (x : (Hom d a))
  : (Id (Hom e b) (comp e d b (comp d a b f x) k) (comp e a b f (comp e d a x k)))
  := (assoc e d a b f x k) ;
# two arrows that act alike in the model are equal in the category
Schema holds_faithful (a : Ob) (b : Ob) (f : (Hom a b)) (g : (Hom a b))
    (e(d : Ob) (x : (Hom d a)) : (Id (Hom d b) (comp d a b f x) (comp d a b g x)))
  : (Id (Hom a b) f g)
  := (trans (Hom a b) f (comp a a b f (ident a)) g (sym (Hom a b) (comp a a b f (ident a)) f (right_id a b f))
       (trans (Hom a b) (comp a a b f (ident a)) (comp a a b g (ident a)) g (e a (ident a)) (right_id a b g))) ;

# ==== the lemma of Yoneda ====
# A presheaf has a set (El d) at every stage d, and restrictions (res d e k) from (El d) to (El e) along k : e -> d. An element x of
# (El c) gives a map of presheaves from y(c), which takes f : d -> c to (res c d f x).

# the maps t of y(c) commute with restriction along k
abbrevType Natural (El(d : Ob) : type) (res(d : Ob) (e : Ob) (k : (Hom e d)) (x : (El d)) : (El e))
    (c : Ob) (t(d : Ob) (f : (Hom d c)) : (El d)) (d : Ob) (e : Ob) (k : (Hom e d)) (f : (Hom d c))
  := (Id (El e) (t e (comp e d c f k)) (res d e k (t d f))) ;

# so every map of presheaves t from y(c) is the map of an element, t at the identity
Schema yoneda (El(d : Ob) : type) (res(d : Ob) (e : Ob) (k : (Hom e d)) (x : (El d)) : (El e))
    (c : Ob) (t(d : Ob) (f : (Hom d c)) : (El d))
    (natural(d : Ob) (e : Ob) (k : (Hom e d)) (f : (Hom d c)) : (Natural El res c t d e k f))
    (d : Ob) (f : (Hom d c))
  : (Id (El d) (t d f) (res c d f (t c (ident c))))
  := (trans (El d) (t d f) (t d (comp d c c (ident c) f)) (res c d f (t c (ident c)))
       (map_eq (Hom d c) (El d) (g. (t d g)) f (comp d c c (ident c) f) (sym (Hom d c) (comp d c c (ident c) f) f (left_id d c f)))
       (natural c d f (ident c))) ;
'''

def type_block(head, *, formation, introduction, elimination, computation, uniqueness):
    """A Type block. Every section is given: its rules, or NoRule with the reason why it has none. So a block cannot lack a section."""
    lines = [f"Type {head}"]
    for name, section in (("Formation", formation), ("Introduction", introduction), ("Elimination", elimination),
                          ("Computation", computation), ("Uniqueness", uniqueness)):
        lines += [f"  {name}", f"    # No rule: {section.reason}" if isinstance(section, NoRule) else f"    {section}"]
    return "\n".join(lines) + "\nEnd ;\n"


@dataclass(frozen=True)
class NoRule:
    reason: str


def object_block(name, premises=""):
    """A type of which only the formation is known."""
    return type_block(name, formation=f"{premises}({name} c) : type ;" if premises else f"{name} : type ;",
        introduction=NoRule("which elements there are depends on the presheaf. Arrows make elements from elements."),
        elimination=NoRule("the type may have elements that no arrow makes, so there is no proof by cases."),
        computation=NoRule("a Computation rule says what an Elimination rule gives, and there is none."),
        uniqueness=NoRule("without an Elimination rule an element has no parts to be put together again from."))


RULES = '''
# ==== the theory ====

{OBJECTS}
Const act (a : Ob) (b : Ob) (f : (Hom a b)) (x : (y a)) |- (act a b f x) : (y b) ;
  Computation
    (a : Ob) (x : (y a)) |- (act a a (ident a) x) =COMP= x : (y a) ;
    (a : Ob) (b : Ob) (c : Ob) (g : (Hom b c)) (f : (Hom a b)) (x : (y a))
      |- (act b c g (act a b f x)) =COMP= (act a c (comp a b c g f) x) : (y c) ;
End ;

# The first rule looks for the word ident. For an arrow that only computes to an identity: (act_ident a f (refl f) x).
Schema act_ident (a : Ob) (f : (Hom a a)) (e : (Id (Hom a a) f (ident a))) (x : (y a)) : (Id (y a) (act a a f x) x)
  := (map_eq (Hom a a) (y a) (g. (act a a g x)) f (ident a) e) ;
'''

POINT_HOLDS = '''# y(terminal) has one element at every stage, so an induction over it has one case
Schema holds_point (d : Ob) (P(x : (Hom d terminal)) : type) (p : (P (to_terminal d))) (x : (Hom d terminal)) : (P x)
  := (transport (x. (P x)) (sym (Hom d terminal) x (to_terminal d) (terminal_unique d x)) p) ;
'''


def comment(text):
    return "".join(f"# {line}\n" for line in textwrap.wrap(text, 120, subsequent_indent="  "))


def write(path, directory):
    """The theory file for the category in the file `path`, to stand in `directory`."""
    names, types = look(path)
    missing = [n for n in NEEDED if n not in names]
    if missing:
        raise NotProved(f"no definition of {', '.join(missing)}")
    some = [n for n in TERMINAL if n in names]
    if some and len(some) < len(TERMINAL):
        raise NotProved(f"a terminal object needs {', '.join(TERMINAL)}; missing: {', '.join(n for n in TERMINAL if n not in names)}")
    new = {"y", "act", "act_ident", "holds_ident", "holds_comp", "holds_natural", "holds_faithful", "Natural", "yoneda"}
    if some:
        new |= {"point", "point_rec", "point_only", "holds_point"}
    if names & new:
        raise NotProved(f"the names {', '.join(sorted(names & new))} are taken by the theory that is written")
    source = os.path.basename(path)
    known = (f"The laws of the category are proved in {source}. No axiom is used there, and every function there ends and has all its cases. What is "
             "assumed there are the rules of " + (f"the types {', '.join(types)}" if types else "no type") + " and of the library std/.")
    model = ("In the presheaf model of these y and act the computation rules below hold, by the theorems holds_ident and holds_comp"
             + (", and point_rec by holds_point" if some else "") + ". That functions, pairs, equality, numbers and lists hold in every category of "
             "presheaves is on paper (docs/explain/THEORY_FACTORY.md).")
    head = (comment(f"The type theory of the presheaves on the category in {source}. Written by tools/theory_factory.py; do not edit.") + "#\n"
            + comment(known) + comment(model)
            + comment("The type checker compares terms by the two rules of act. It may not see that two terms are equal when this needs a law of the "
                      "category that does not hold by computing; then the law is applied as a theorem.") + "\n")
    uses = "".join(f'use "{os.path.relpath(p, directory)}";\n' for p in (path, os.path.join(STD, "functions.obt"), os.path.join(STD, "identity.obt")))
    text = head + uses + THEORY + (POINT_HOLDS if some else "") + RULES.replace("{OBJECTS}", object_block("y", "(c : Ob) |- "))
    if some:
        text += '''
# ==== the terminal object ====

Const point point : (y terminal) ; End ;

Const point_rec (P(x : (y terminal)) : type) (p : (P point)) (x : (y terminal)) |- (point_rec P p x) : (P x) ;
  Computation
    (P(x : (y terminal)) : type) (p : (P point)) |- (point_rec P p point) =COMP= p : (P point) ;
End ;

Schema point_only (x : (y terminal)) : (Id (y terminal) x point) := (point_rec (x. (Id (y terminal) x point)) (refl point) x) ;
'''
    return text
