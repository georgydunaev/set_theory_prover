#!/usr/bin/env python3
"""The abbreviations of the .mktd3 language: formula and class definitions with parameters, theorem
binders, h[a, b], let val, elim_in and intro_in, use. Every accepted program is also checked by the
MKTD3 kernel (NBGKernelBridge), and its statement is compared with the one written out in full."""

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


# name -> program that the front end and the kernel accept
ACCEPTED = {
    "formula_in_braces": same("formula R = Set(V) -> Bot;",
                              "Set({ x | R })", "Set({ x | Set(V) -> Bot })"),
    "class": same(f"class Russell = {RUSSELL};", "Set(Russell)", f"Set({RUSSELL})"),
    "class_in_class": same(f"class Russell = {RUSSELL}; class Pair = {{Russell, V}};",
                           "Pair in V", f"{{{RUSSELL}, V}} in V"),
    "class_parameters": same("class Inter(A, B) = { u | u in A /\\ u in B };",
                             "forall (X Y : Class). Set(Inter(Y, X))",
                             "forall (X Y : Class). Set({ u | u in Y /\\ u in X })"),
    "swapped_arguments": same(SUB, "forall (A B : Class). Sub(B, A)",
                              "forall (A B z : Class). z in B -> z in A"),
    "class_argument_not_captured": same(SUB, "forall (z B : Class). Sub(z, B)",
                                        "forall (z B : Class). forall (w : Class). w in z -> w in B"),
    "formula_parameter": same(NOT, "forall (x : Class). Not(x in V)", "forall (x : Class). x in V -> Bot"),
    "formula_argument_not_captured": same(
        "formula Every(P : Formula) = forall (x : Class). x = x -> P;",
        "forall (x : Class). Every(x in V)", "forall (x : Class). forall (y : Class). y = y -> x in V"),
    "formula_argument_in_parentheses": same(
        NOT, "forall (A B : Class). Not((Set(A) /\\ Set(B)))", "forall (A B : Class). (Set(A) /\\ Set(B)) -> Bot"),
    "two_names_as_conjunction": same(
        f"{NOT} formula F = Set(V); formula G = Set(On);", "Not((F /\\ G))", "(Set(V) /\\ Set(On)) -> Bot"),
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
    "bound_variable_hides_definition": same("class C = V;", "forall (C : Class). Set(C)",
                                            "forall (X : Class). Set(X)"),
    "power_class_and_parameter_P": same(
        "formula InPower(P : Formula, A) = P -> Set(Pow(A));",
        "forall (A : Class). InPower(Set(A), A)", "forall (A : Class). Set(A) -> Set(P(A))"),
    "in_a_proof": NOT + """
        formula R(x) = Not(x in x);
        theorem t (z : Class) (h : z in { x | R(x) }) : R(z) = snd(fst(compr(x. R(x), z)) h);""",
    "binders": """
        theorem sym2 (A B : Class) (h : A = B) : B = A = sym(h);
        theorem full : forall (A : Class). forall (B : Class). A = B -> B = A = sym2;""",
    "binders_in_proofs": """
        theorem t : forall (A B : Class). Set(A) -> Set(B) -> Set(A) =
          Lam (A B : Class) => fn (a : Set(A)) (b : Set(B)) => a;""",
    "name_equals_hypothesis": "formula F = Set(V); theorem t (h : F) : F = h;",
    "instances": """
        theorem third (A B C : Class) (h : Set(C)) : Set(C) = h;
        theorem t (X : Class) (h : Set([X, [X, X]])) : Set([X, [X, X]]) = third[X, {X}, [X, [X, X]]] h;
        theorem first (h : forall (A : Class). Set(A)) (X : Class) : Set([X, X]) = h[[X, X]];""",
    "let": """
        theorem t (A B : Class) (h : Set(A) /\\ Set(B)) : Set(B) /\\ Set(A) =
          let val a : Set(A) = fst(h)
              val b : Set(B) = snd(h)
          in pair(b, a) end;""",
    "let_nested": """
        theorem t (A B : Class) (h : A = B) : A = B =
          let val k : B = A = let val g : B = A = sym(h) in g end in sym(k) end;""",
    "membership": """
        class Inter(A, B) = { u | u in A /\\ u in B };
        theorem swap (A B z : Class) (h : z in Inter(A, B)) : z in Inter(B, A) =
          let val k : Set(z) /\\ (z in A /\\ z in B) = elim_in(h)
          in intro_in(z in Inter(B, A), fst(k), pair(snd(snd(k)), fst(snd(k)))) end;""",
    "membership_under_case_and_unpack": """
        theorem t (z A : Class)
            (h : (exists (y : Class). z in { x | x in y }) \\/ z in { x | x in A }) : Set(z) =
          case h of
            inl e => unpack e as (y, k) in_let fst(elim_in(k))
          | inr k => fst(elim_in(k));""",
}

# comprehension for a formula that quantifies over all classes: BASE and MKTD2 have it, NBGT has not
IMPREDICATIVE = "theorem t (z : Class) : z in { x | forall (Y : Class). x in Y -> x in Y } -> Set(z) = " \
                "fn (h : z in { x | forall (Y : Class). x in Y -> x in Y }) => " \
                "fst(fst(compr(x. forall (Y : Class). x in Y -> x in Y, z)) h);"
# a theorem about sets whose proof uses a class
ABOUT_SETS = """theorem t (x y : Set) (h : y = x) : x = y =
  let val k : V = V = refl(V) in sym(h) end;"""

# name -> program that names one of the six theories
IN_THEORY = {
    "impredicative_in_BASE": "theory BASE; " + IMPREDICATIVE,
    "impredicative_in_MKTD1": "theory MKTD1; " + IMPREDICATIVE,
    "impredicative_in_MKTD2": "theory MKTD2; " + IMPREDICATIVE,
    "sets_in_ZFCT": "theory ZFCT; " + ABOUT_SETS,
    "sets_in_NBGT": "theory NBGT; " + ABOUT_SETS,
}

NO_THEORY = ["\ntheorem t (h : Top) : Top = h;", "", "class C = V; theory NBGT;"]

# name -> (program, words of the error message)
REJECTED = {
    "undefined_formula": ("theorem t (h : Set({ x | Typo })) : Set(V) = h;", ["Typo", "defined formula name", "line 1"]),
    "undefined_with_argument": ("theorem t (h : Set(Typo(x in x))) : Set(V) = h;", ["'Typo' is not defined"]),
    "free_variable": ("\nformula InA = z in A;", ["InA", "z, A", "InA(z, A)", "line 2"]),
    "duplicate": ("formula F = Top; class F = V;", ["'F' is already defined"]),
    "use_before_definition": ("class C = { x | Later(x) }; formula Later(x) = Set(x);", ["Later"]),
    "self_use": ("formula F(x) = F(x);", ["'F'", "defined formula name"]),
    "argument_count": (f"{SUB} theorem t (h : Sub(V)) : Set(V) = h;", ["'Sub' takes 2 argument(s), got 1"]),
    "missing_arguments": (f"{SUB} theorem t (h : Sub) : Set(V) = h;", ["'Sub' takes 2 argument(s), got 0"]),
    "formula_for_class": (f"{SUB} theorem t (h : Sub(V, V in V)) : Set(V) = h;", ["argument of 'Sub' must be a class"]),
    "class_for_formula": (f"{NOT} theorem t (h : Not({{V}})) : Set(V) = h;", ["argument of 'Not' must be a formula"]),
    "class_name_for_formula": (f"{NOT} class C = V; theorem t (h : Not(C)) : Set(V) = h;", ["'C' is a class"]),
    "predicate_without_variable": (f"{AT_MOST_ONE} theorem t (h : AtMostOne(V in V)) : Set(V) = h;", ["u. u in A"]),
    "formula_as_class": ("formula F = Top; theorem t (h : Set(F)) : Set(V) = h;", ["'F' is a formula"]),
    "builtin_name": ("class V = { x | Top };", ["'V' is built in"]),
    "definition_as_proof": ("formula F = Top; theorem t : Top = F;", ["Cannot use formula definition 'F"]),
    "line_of_syntax_error": ("theory MKTD3;\n\ntheorem t (A : Class) :\n  Set(A) -> Set(A) =\n  fn (h Set(A)) => h;", ["line 5"]),
    "elim_in_wrong_type": ("theorem t (h : Set(V)) : Set(V) = fst(elim_in(h));", ["elim_in needs a membership"]),
    "binder_is_not_a_proof": ("theorem t (A B : Class) (h : A = B) : Set(A) = h;", ["proof type mismatch"]),
    "let_wrong_type": ("theorem t (A B : Class) (h : Set(A)) : Set(B) = let val k : Set(B) = h in k end;", ["Type mismatch"]),
    # the bound z of Sub must not capture the argument z
    "capture_would_prove": (f"{SUB} theorem t (z B : Class) (h : forall (w : Class). w in w -> w in B) : Sub(z, B) = h;",
                            ["proof type mismatch"]),
    "no_theory": (NO_THEORY[0], ["begins with its theory", "line 2"]),
    "empty_file": (NO_THEORY[1], ["begins with its theory"]),
    "theory_after_a_definition": (NO_THEORY[2], ["begins with its theory"]),
    "weaker_theory_later": ("theory BASE; theorem a (h : Top) : Top = h; theory NBGT;", ["weaker theory"]),
    "impredicative_in_NBGT": ("theory NBGT; " + IMPREDICATIVE, ["Predicative Comprehension violation"]),
    "class_quantifier_in_ZFCT": ("theory ZFCT; theorem t (A : Class) : A = A = refl(A);", ["quantifier over all classes (A)"]),
    "class_term_in_ZFCT": ("theory ZFCT; theorem t : V = V = refl(V);", ["speaks only about sets"]),
    "class_definition_in_ZFCT": ("theory ZFCT; class C = { x | Top }; theorem t : C = C = refl(C);", ["speaks only about sets"]),
    "free_variable_in_ZFCT": ("theory ZFCT; theorem t : a = a = refl(a);", []),
    "unknown_theory": ("theory ZFD; theorem t : Top = unit;", ["Unknown theory", "NBGT, BASE, MKTD1, MKTD2, MKTD3, ZFCT"]),
    # FACTBOOK section 1: a file names one of six theories; no other name stands for one of them
    "former_theory_name_NBG1": ("theory NBG1; theorem t : Top = unit;", ["Unknown theory: NBG1"]),
    "former_theory_name_level": ("theory NBG_Predicative; theorem t : Top = unit;", ["Unknown theory"]),
    "use_missing_file": ("use \"no_such_file.mktd3\";", ["Cannot read the file"]),
}


def with_theory(source):
    return source if source.startswith("theory") or source in NO_THEORY else "theory NBGT; " + source


def run(snippets):
    """snippets: SML expressions of type string; returns their values, in order."""
    script = build_nbg_load_preamble() + "\nopen NBGCompiler; open NBGSurfaceCompiler;\n" + r"""
fun verdict f =
  let val ds = f ()
      val bad = List.mapPartial (fn (n, SOME m) => SOME (n ^ ": " ^ m) | _ => NONE) (NBGKernelBridge.elaborateDeclarations ds)
  in if List.null bad then "ACCEPTED " ^ String.concatWith "," (List.map #name (ds : CheckedTheorem list))
     else "KERNEL " ^ String.concatWith "; " bad end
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
                "lib/common.mktd3": f"theory NBGT;\nclass Russell = {RUSSELL};\ntheorem id (A : Class) (h : Set(A)) : Set(A) = h;\n",
                "lib/more.mktd3": "theory NBGT;\nuse \"common.mktd3\";\nclass Two = {Russell};\n",
                # common.mktd3 is reached twice, with two spellings, and read once
                "main.mktd3": "theory NBGT;\nuse \"lib/more.mktd3\";\nuse \"lib/../lib/./common.mktd3\";\n"
                            "theorem t (h : Set(Two)) : Set({Russell}) = id[Two] h;\n",
                "a.mktd3": "theory NBGT;\nuse \"b.mktd3\";\n",
                "b.mktd3": "theory NBGT;\nuse \"./a.mktd3\";\n",
                "other.mktd3": "theory ZFCT;\n",
                "mixed.mktd3": "theory NBGT;\nuse \"other.mktd3\";\n",
                "bad.mktd3": "theory NBGT;\nuse \"lib/wrong.mktd3\";\n",
                "lib/wrong.mktd3": "theory NBGT;\n\ntheorem t : Set(V) = unit;\n",
            }
            os.mkdir(os.path.join(work, "lib"))
            for name, text in files.items():
                with open(os.path.join(work, name), "w", encoding="ascii") as f:
                    f.write(text)
            path = lambda name: sml_string(os.path.join(work, name))  # noqa: E731
            main, cycle, bad, mixed = run([f"extractCheckedTheorems {path(n)}" for n in ("main.mktd3", "a.mktd3", "bad.mktd3", "mixed.mktd3")])
        self.assertEqual(main, "ACCEPTED id,t")
        self.assertIn("makes a cycle", cycle)
        self.assertIn("uses only files of its own theory", mixed)
        self.assertIn("wrong.mktd3, line 3", bad)

    def test_generated_files_are_current(self):
        proc = subprocess.run([sys.executable, os.path.join(REPO_DIR, "tools", "generate_common_nbg.py"), "--check"],
                              text=True, capture_output=True, timeout=100)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)


if __name__ == "__main__":
    unittest.main()
