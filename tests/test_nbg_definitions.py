#!/usr/bin/env python3
"""The abbreviations of the .mktd3 language: formula and class definitions with parameters, theorem
binders, h[a, b], let val, elim_in and intro_in, use. Every accepted program is also checked by the
MKTD3 pedestal (ProofExpressionToPedestal), and its statement is compared with the one written out in full."""

import os
import subprocess
import sys
import tempfile
import unittest

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_DIR)

from tools.polyml import build_nbg_load_preamble, find_poly_binary  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402

RUSSELL = "{ x | x in x -> Bot }"
SUB = "formula Sub(A, B) = forall (z : Class). z in A -> z in B;"
NOT = "formula Not(P : Formula) = P -> Bot;"
AT_MOST_ONE = "formula AtMostOne(P(x) : Formula) = forall (x y : Class). P(x) /\\ P(y) -> x = y;"


def same(definitions, short, full, proof=None):
    """`short` and `full` are one statement: each proves the other."""
    return (f"{definitions}\ntheorem a (h : {short}) : {full} := h;\n"
            f"theorem b (h : {full}) : {short} := h;")


# name -> program that the front end and the pedestal accept
ACCEPTED = {
    "formula_in_braces": same("formula R = isSet(V) -> Bot;",
                              "isSet({ x | R })", "isSet({ x | isSet(V) -> Bot })"),
    "class": same(f"class Russell = {RUSSELL};", "isSet(Russell)", f"isSet({RUSSELL})"),
    "class_in_class": same(f"class Russell = {RUSSELL}; class Pair = {{Russell, V}};",
                           "Pair in V", f"{{{RUSSELL}, V}} in V"),
    "class_parameters": same("class Inter(A, B) = { u | u in A /\\ u in B };",
                             "forall (X Y : Class). isSet(Inter(Y, X))",
                             "forall (X Y : Class). isSet({ u | u in Y /\\ u in X })"),
    "swapped_arguments": same(SUB, "forall (A B : Class). Sub(B, A)",
                              "forall (A B z : Class). z in B -> z in A"),
    "class_argument_not_captured": same(SUB, "forall (z B : Class). Sub(z, B)",
                                        "forall (z B : Class). forall (w : Class). w in z -> w in B"),
    "formula_parameter": same(NOT, "forall (x : Class). Not(x in V)", "forall (x : Class). x in V -> Bot"),
    "formula_argument_not_captured": same(
        "formula Every(P : Formula) = forall (x : Class). x = x -> P;",
        "forall (x : Class). Every(x in V)", "forall (x : Class). forall (y : Class). y = y -> x in V"),
    "formula_argument_in_parentheses": same(
        NOT, "forall (A B : Class). Not((isSet(A) /\\ isSet(B)))", "forall (A B : Class). (isSet(A) /\\ isSet(B)) -> Bot"),
    "two_names_as_conjunction": same(
        f"{NOT} formula F = isSet(V); formula G = isSet(ON);", "Not((F /\\ G))", "(isSet(V) /\\ isSet(ON)) -> Bot"),
    "predicate_parameter": same(AT_MOST_ONE, "forall (A : Class). AtMostOne(u. u in A)",
                                "forall (A x y : Class). x in A /\\ y in A -> x = y"),
    "predicate_argument_not_captured": same(
        AT_MOST_ONE, "forall (x : Class). AtMostOne(u. u in x)",
        "forall (c : Class). forall (a b : Class). a in c /\\ b in c -> a = b"),
    "predicate_by_name": same(f"{AT_MOST_ONE} formula Universal(A) = V c= A;", "AtMostOne(Universal)",
                              "forall (x y : Class). V c= x /\\ V c= y -> x = y"),
    "parameter_passed_on": same(
        f"{AT_MOST_ONE} {NOT} formula One(P(x) : Formula) = AtMostOne(P) /\\ Not(Not(exists (x : Class). P(x)));",
        "forall (A : Class). One(u. u in A)",
        "forall (A : Class). (forall (x y : Class). x in A /\\ y in A -> x = y) /\\ "
        "(((exists (x : Class). x in A) -> Bot) -> Bot)"),
    "same_parameter_names": same(f"{SUB} formula Sup(A, B) = Sub(B, A);", "forall (A B : Class). Sup(A, B)",
                                 "forall (A B z : Class). z in B -> z in A"),
    "bound_variable_hides_definition": same("class C = V;", "forall (C : Class). isSet(C)",
                                            "forall (X : Class). isSet(X)"),
    "power_class_and_parameter_P": same(
        "formula InPower(P : Formula, A) = P -> isSet(Pow(A));",
        "forall (A : Class). InPower(isSet(A), A)", "forall (A : Class). isSet(A) -> isSet(P(A))"),
    "in_a_proof": NOT + """
        formula R(x) = Not(x in x);
        theorem t (z : Class) (h : z in { x | R(x) }) : R(z) = snd(fst(compr(x. R(x), z)) h);""",
    "binders": """
        theorem sym2 (A B : Class) (h : A = B) : B = A = sym(h);
        theorem full : forall (A : Class). forall (B : Class). A = B -> B = A = sym2;""",
    "binders_in_proofs": """
        theorem t : forall (A B : Class). isSet(A) -> isSet(B) -> isSet(A) =
          Lam (A B : Class) => fn (a : isSet(A)) (b : isSet(B)) => a;""",
    "name_equals_hypothesis": "formula F = isSet(V); theorem t (h : F) : F = h;",
    "instances": """
        theorem third (A B C : Class) (h : isSet(C)) : isSet(C) = h;
        theorem t (X : Class) (h : isSet([X, [X, X]])) : isSet([X, [X, X]]) = third[X, {X}, [X, [X, X]]] h;
        theorem first (h : forall (A : Class). isSet(A)) (X : Class) : isSet([X, X]) = h[[X, X]];""",
    "let": """
        theorem t (A B : Class) (h : isSet(A) /\\ isSet(B)) : isSet(B) /\\ isSet(A) =
          let val a : isSet(A) = fst(h)
              val b : isSet(B) = snd(h)
          in pair(b, a) end;""",
    "let_nested": """
        theorem t (A B : Class) (h : A = B) : A = B =
          let val k : B = A = let val g : B = A = sym(h) in g end in sym(k) end;""",
    "membership": """
        class Inter(A, B) = { u | u in A /\\ u in B };
        theorem swap (A B z : Class) (h : z in Inter(A, B)) : z in Inter(B, A) =
          let val k : isSet(z) /\\ (z in A /\\ z in B) = elim_in(h)
          in intro_in(z in Inter(B, A), fst(k), pair(snd(snd(k)), fst(snd(k)))) end;""",
    "membership_under_case_and_unpack": """
        theorem t (z A : Class)
            (h : (exists (y : Class). z in { x | x in y }) \\/ z in { x | x in A }) : isSet(z) =
          case h of
            inl e => unpack e as (y, k) in_let fst(elim_in(k))
          | inr k => fst(elim_in(k));""",
}

# comprehension for a formula that quantifies over all classes
IMPREDICATIVE = "theorem t (z : Class) : z in { x | forall (Y : Class). x in Y -> x in Y } -> isSet(z) = " \
                "fn (h : z in { x | forall (Y : Class). x in Y -> x in Y }) => " \
                "fst(fst(compr(x. forall (Y : Class). x in Y -> x in Y, z)) h);"
# a theorem about sets whose proof uses a class
ABOUT_SETS = """theorem t (x y : Set) (h : y = x) : x = y =
  let val k : V = V = refl(V) in sym(h) end;"""

# name -> program of the theory MKTD3, the only theory of a .mktd3 file (decision mktd3/one-theory)
IN_THEORY = {
    "impredicative": "theory MKTD3; " + IMPREDICATIVE,
    "about_sets": "theory MKTD3; " + ABOUT_SETS,
}

NO_THEORY = ["\ntheorem t (h : Top) : Top = h;", "", "class C = V; theory MKTD3;"]

# name -> (program, words of the error message)
REJECTED = {
    "undefined_formula": ("theorem t (h : isSet({ x | Typo })) : isSet(V) = h;", ["Typo", "defined formula name", "line 1"]),
    "undefined_with_argument": ("theorem t (h : isSet(Typo(x in x))) : isSet(V) = h;", ["'Typo' is not defined"]),
    "free_variable": ("\nformula InA = z in A;", ["InA", "z, A", "InA(z, A)", "line 2"]),
    "duplicate": ("formula F = Top; class F = V;", ["'F' is already defined"]),
    "use_before_definition": ("class C = { x | Later(x) }; formula Later(x) = isSet(x);", ["Later"]),
    "self_use": ("formula F(x) = F(x);", ["'F'", "defined formula name"]),
    "argument_count": (f"{SUB} theorem t (h : Sub(V)) : isSet(V) = h;", ["'Sub' takes 2 argument(s), got 1"]),
    "missing_arguments": (f"{SUB} theorem t (h : Sub) : isSet(V) = h;", ["'Sub' takes 2 argument(s), got 0"]),
    "formula_for_class": (f"{SUB} theorem t (h : Sub(V, V in V)) : isSet(V) = h;", ["argument of 'Sub' must be a class"]),
    "class_for_formula": (f"{NOT} theorem t (h : Not({{V}})) : isSet(V) = h;", ["argument of 'Not' must be a formula"]),
    "class_name_for_formula": (f"{NOT} class C = V; theorem t (h : Not(C)) : isSet(V) = h;", ["'C' is a class"]),
    "predicate_without_variable": (f"{AT_MOST_ONE} theorem t (h : AtMostOne(V in V)) : isSet(V) = h;", ["u. u in A"]),
    "formula_as_class": ("formula F = Top; theorem t (h : isSet(F)) : isSet(V) = h;", ["'F' is a formula"]),
    "builtin_name": ("class V = { x | Top };", ["'V' is built in"]),
    "definition_as_proof": ("formula F = Top; theorem t : Top = F;", ["Cannot use formula definition 'F"]),
    "line_of_syntax_error": ("theory MKTD3;\n\ntheorem t (A : Class) :\n  isSet(A) -> isSet(A) =\n  fn (h isSet(A)) => h;", ["line 5"]),
    "elim_in_wrong_type": ("theorem t (h : isSet(V)) : isSet(V) = fst(elim_in(h));", ["elim_in needs a membership"]),
    "binder_is_not_a_proof": ("theorem t (A B : Class) (h : A = B) : isSet(A) = h;", ["proof type mismatch"]),
    "let_wrong_type": ("theorem t (A B : Class) (h : isSet(A)) : isSet(B) = let val k : isSet(B) = h in k end;", ["Type mismatch"]),
    # the bound z of Sub must not capture the argument z
    "capture_would_prove": (f"{SUB} theorem t (z B : Class) (h : forall (w : Class). w in w -> w in B) : Sub(z, B) = h;",
                            ["proof type mismatch"]),
    "no_theory": (NO_THEORY[0], ["begins with its theory", "line 2"]),
    "empty_file": (NO_THEORY[1], ["begins with its theory"]),
    "theory_after_a_definition": (NO_THEORY[2], ["begins with its theory"]),
    "second_theory_line": ("theory MKTD3; theorem a (h : Top) : Top = h; theory MKTD3;", ["names its theory once"]),
    # decision mktd3/one-theory: every other name is refused, the former names of FACTBOOK section 1 too
    "other_theory_NBGT": ("theory NBGT; theorem t : Top = unit;", ["is of the theory MKTD3, not NBGT"]),
    "other_theory_ZFCT": ("theory ZFCT; theorem t : Top = unit;", ["is of the theory MKTD3, not ZFCT"]),
    "other_theory_BASE": ("theory BASE; theorem t : Top = unit;", ["is of the theory MKTD3, not BASE"]),
    "other_theory_MKTD1A": ("theory MKTD1A; theorem t : Top = unit;", ["is of the theory MKTD3, not MKTD1A"]),
    "other_theory_MKTD2": ("theory MKTD2; theorem t : Top = unit;", ["is of the theory MKTD3, not MKTD2"]),
    "other_theory_ZFD": ("theory ZFD; theorem t : Top = unit;", ["is of the theory MKTD3, not ZFD"]),
    "other_theory_NBG1": ("theory NBG1; theorem t : Top = unit;", ["is of the theory MKTD3, not NBG1"]),
    "use_missing_file": ("use \"no_such_file.mktd3\";", ["Cannot read the file"]),
}


def with_theory(source):
    return source if source.startswith("theory") or source in NO_THEORY else "theory MKTD3; " + source


def run(snippets):
    """snippets: SML expressions of type string; returns their values, in order."""
    script = build_nbg_load_preamble() + "\nopen ProofExpressions; open ProofExpressionReader;\n" + r"""
fun verdict f =
  let val ds = f ()
      val bad = List.mapPartial (fn (n, SOME m) => SOME (n ^ ": " ^ m) | _ => NONE) (ProofExpressionToPedestal.elaborateDeclarations ds)
  in if List.null bad then "ACCEPTED " ^ String.concatWith "," (List.map #name (ds : CheckedTheorem list))
     else "PEDESTAL " ^ String.concatWith "; " bad end
  handle TypeError m => "REJECTED " ^ m;
fun out s = print ("RESULT " ^ String.toString s ^ "\n");
""" + "\n".join(f"val _ = out (verdict (fn () => {e}));" for e in snippets) + "\n"
    proc = subprocess.run([find_poly_binary(), "-q", "--error-exit", "--maxheap", "1500"], input=script,
                          text=True, capture_output=True, timeout=110, cwd=REPO_DIR)
    results = [line[len("RESULT "):] for line in proc.stdout.splitlines() if line.startswith("RESULT ")]
    if len(results) != len(snippets):
        raise AssertionError(proc.stdout[-3000:] + proc.stderr[-1000:])
    return results


class TestNBGDefinitions(unittest.TestCase):
    def test_programs(self):
        accepted = {**{n: "theory MKTD3; " + p for n, p in ACCEPTED.items()}, **IN_THEORY}
        names = list(accepted) + list(REJECTED)
        sources = [accepted[n] if n in accepted else with_theory(REJECTED[n][0]) for n in names]
        results = run([f"extractCheckedTheoremsFromString {sml_string(s)}" for s in sources])
        for name, result in zip(names, results):
            with self.subTest(name):
                if name in accepted:
                    self.assertTrue(result.startswith("ACCEPTED "), result)
                else:
                    self.assertTrue(result.startswith("REJECTED "), result)
                    for words in REJECTED[name][1]:
                        self.assertIn(words, result)

    def test_use(self):
        with tempfile.TemporaryDirectory() as work:
            files = {
                "lib/common.mktd3": f"theory MKTD3;\nclass Russell = {RUSSELL};\ntheorem id (A : Class) (h : isSet(A)) : isSet(A) = h;\n",
                "lib/more.mktd3": "theory MKTD3;\nuse \"common.mktd3\";\nclass Two = {Russell};\n",
                # common.mktd3 is reached twice, with two spellings, and read once
                "main.mktd3": "theory MKTD3;\nuse \"lib/more.mktd3\";\nuse \"lib/../lib/./common.mktd3\";\n"
                            "theorem t (h : isSet(Two)) : isSet({Russell}) = id[Two] h;\n",
                "a.mktd3": "theory MKTD3;\nuse \"b.mktd3\";\n",
                "b.mktd3": "theory MKTD3;\nuse \"./a.mktd3\";\n",
                "other.mktd3": "theory ZFCT;\n",
                "mixed.mktd3": "theory MKTD3;\nuse \"other.mktd3\";\n",
                "bad.mktd3": "theory MKTD3;\nuse \"lib/wrong.mktd3\";\n",
                "lib/wrong.mktd3": "theory MKTD3;\n\ntheorem t : isSet(V) = unit;\n",
            }
            os.mkdir(os.path.join(work, "lib"))
            for name, text in files.items():
                with open(os.path.join(work, name), "w", encoding="ascii") as f:
                    f.write(text)
            path = lambda name: sml_string(os.path.join(work, name))  # noqa: E731
            main, cycle, bad, mixed = run([f"extractCheckedTheorems {path(n)}" for n in ("main.mktd3", "a.mktd3", "bad.mktd3", "mixed.mktd3")])
        self.assertEqual(main, "ACCEPTED id,t")
        self.assertIn("makes a cycle", cycle)
        self.assertIn("is of the theory MKTD3, not ZFCT", mixed)
        self.assertIn("wrong.mktd3, line 3", bad)


if __name__ == "__main__":
    unittest.main()
