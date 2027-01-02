#!/usr/bin/env python3
"""Local notation in theory files: tools/theory_notation.py writes it out, and the type checker reads the result."""
import os
import pathlib
import sys
import tempfile
import unittest

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from tools import definition_examples, theory_files, theory_notation, view_obt  # noqa: E402
from tools.theory_check import obt_verdicts  # noqa: E402

FIELD = os.path.join(REPO, "texts", "common", "ordered_field.obt")
SPACE = os.path.join(REPO, "texts", "analysis", "normed_space.obt")
SIGNS = """Notation signs (M : Mon) ;
let F := (el M) ;
let 1 := (one M) ;
let x * y := (mul M x y) ;
let x = y := (Id F x y) ;
End ;
"""


def words(text):
    return [t[1] for t in theory_notation.Reader(text).tokens]


def written(text, notations=None):
    return theory_notation.written_out(text, notations or {}, "t.obt")[0]


class TestTheoryNotation(unittest.TestCase):
    def gives(self, text, expected):
        self.assertEqual(words(written(text)), words(expected))

    def refuses(self, text, message):
        with self.assertRaises(theory_notation.NotationError) as caught:
            written(text)
        self.assertIn(message, str(caught.exception))

    def test_a_text_without_the_forms_stays(self):
        text = "# Section\nSchema a (where : A) : B := (f where) ;\nThm by : (at x) := sym ;\n"
        self.assertEqual(written(text), text)
        mixed = "Thm  a :  b := c ;  # kept\n" + "Section (A : type) ;\nThm d : A := e ;\nEnd ;\n"
        self.assertTrue(written(mixed).startswith("Thm  a :  b := c ;  # kept\n"))

    def test_sections(self):
        self.gives("Section (A : type) ; Schema i (x y : A) : A := x ;\n"
                   "Section (h : (P A)) ; Thm t : (P A) := h ; Axm a (f(x : A) : A) : (Q f) ; End ; Thm s : A := c ; End ; Thm u : B := b ;",
                   "Schema i (A : type) (x : A) (y : A) : A := x ; Schema t (A : type) (h : (P A)) : (P A) := h ;\n"
                   "Axm a (A : type) (h : (P A)) (f(x : A) : A) : (Q f) ; Schema s (A : type) : A := c ; Thm u : B := b ;")

    def test_lines_keep_their_numbers(self):
        text = SIGNS + "Section (M : Mon) ;\nopen signs M ;\n\nThm a :\n  1 = 1\n:= p ;\nEnd ;\nThm last : x := y ;\n"
        result = written(text)
        self.assertEqual(result.count("\n"), text.count("\n"))
        line = lambda t, word: next(i for i, s in enumerate(t.split("\n")) if word in s)
        for word in (" a ", " last "):
            self.assertEqual(line(result, word), line(text, word))

    def test_signs(self):
        head = "Section (A : type) ; let x + y := (p x y) ; let x - y := (m x y) ; let - x := (n x) ; let x * y := (t x y) ;" \
               "let x <= y := (le x y) ; let |x| := (abs x) ; let inv x := (i x) ; let two := (s 1) ; "
        for term, expected in {
                "a + b * c <= d": "(le (p a (t b c)) d)", "a + b + c": "(p (p a b) c)", "a - b - c": "(m (m a b) c)", "a - (b - c)": "(m a (m b c))",
                "- a + b": "(p (n a) b)", "|a * b| * |c|": "(t (abs (t a b)) (abs c))", "inv a * b": "(t (i a) b)", "inv (a * b)": "(i (t a b))",
                "f a + g (x. x + a)": "(p (f a) (g (x. (p x a))))", "(two)": "(s 1)", "(two a)": "((s 1) a)",
                "(Sigma (x : A) * x * x)": "(Sigma (x : A) * (t x x))", "| -a|": "(abs (n a))"}.items():
            with self.subTest(term=term):
                self.gives(f"{head} Thm a : {term} := q ; End ;", f"Schema a (A : type) : {expected} := q ;")
        self.refuses(head + "Thm a : - a * b := q ; End ;", "parentheses")
        self.refuses(head + "Thm a : a <= b <= c := q ; End ;", "expected :=")
        self.refuses(head + "Thm a : a / b := q ; End ;", "no notation /")
        self.refuses(head + "Thm a : inv := q ; End ;", "argument")

    def test_not_equal_has_two_forms(self):
        for sign in ("≠", "/="):
            self.gives(f"Section (A : type) ; let x {sign} y := (n x y) ; Thm a : b ≠ c := q ; End ;", "Schema a (A : type) : (n b c) := q ;")

    def test_subscripts(self):
        """The subscript is the last parameter of the sign, so one definition serves every space."""
        head = "Section (K : type) ; let F := (rel K) ; let x + y := (p x y) ; let x +_E y := (add E x y) ; let -_E x := (neg E x) ;" \
               "let c *_E x := (sc E c x) ; let |x|_E := (norm E x) ; let 0_E := (zero E) ; let x =_E y := (Id (vec E) x y) ; let P := (prod K) ;"
        for term, expected in {
                "|c *_A x +_A y|_A + |z|_B": "(p (norm A (add A (sc A c x) y)) (norm B z))", "x +_P 0_P": "(add (prod K) x (zero (prod K)))",
                "f 0_A x =_A -_A y": "(Id (vec A) (f (zero A) x) (neg A y))", "1_A": "1_A"}.items():
            with self.subTest(term=term):
                self.gives(f"{head} Thm a : {term} := q ; End ;", f"Schema a (K : type) : {expected} := q ;")
        self.refuses(head + "Thm a : x <_A y := q ; End ;", "no notation <_")
        self.gives(head + "Thm a : x =_A z := calc c *_A x =_A d *_A x by sym e in F =_A z by h ; End ;",
                   "Schema a (K : type) : (Id (vec A) x z) := (eq_trans (vec A) (sc A c x) (sc A d x) z\n"
                   "(eq_map (rel K) (vec A) (u. (sc A u x)) c d (eq_sym (rel K) d c e)) h) ;")

    def test_a_subscript_with_its_own_meaning(self):
        """With C declared, the definition is for this subscript only, and goes before the one for any subscript."""
        head = "Section (K : type) ; let x +_E y := (add E x y) ; let 0_E := (zero E) ; let C := (cx K) ; let x +_C y := (plus x y) ;" \
               "let -_C x := (minus x) ; let 0_C := (nil C) ; let x =_C y := (Id C x y) ;"
        self.gives(head + "Thm a : f (a +_C -_C b) (a +_B 0_B) 0_C := calc a =_C b by p =_C c by q ; End ;".replace("+_C -_C b", "+_C (-_C b)"),
                   "Schema a (K : type) : (f (plus a (minus b)) (add B a (zero B)) (nil (cx K))) := (eq_trans (cx K) a b c p q) ;")
        self.refuses(head + "Thm a : (All (C : B) -> (P (x +_C y))) := p ; End ;", "C has another meaning here")
        self.refuses("Section (A : type) ; let b_ := A ; End ;", "b_ ends with _")

    def test_scaling(self):
        """c x is a multiple where the declared types show it, and an application everywhere else."""
        head = "Section (K : type) (E D : (Space K)) (c d : (num K)) (x y : (vec E)) (z : (vec D)) (f : (Pi (t : (num K)) -> (vec E))) (T : (Fun E D)) ;" \
               "let 1 := (one K) ; let a + b := (p a b) ; let a * b := (m a b) ; let v +_F w := (add F v w) ; let |v|_F := (norm F v) ; let -_F v := (neg F v) ;" \
               "let (a : (num K)) \\Scaling_F (v : (vec F)) := (sc F a v) ; "
        parameters = "(K : type) (E : (Space K)) (D : (Space K)) (c : (num K)) (d : (num K)) (x : (vec E)) (y : (vec E)) (z : (vec D)) (f : (Pi (t : (num K)) -> (vec E))) (T : (Fun E D))"
        for term, expected in {
                "c x": "(sc E c x)", "c z": "(sc D c z)", "c \\Scaling_E g c": "(sc E c (g c))", "(c + d) x +_E y": "(add E (sc E (p c d) x) y)",
                "c * d \\Scaling_E x": "(sc E (m c d) x)", "c (d x)": "(sc E c (sc E d x))", "1 x": "(sc E (one K) x)", "|x|_E z": "(sc D (norm E x) z)",
                "c (x +_E y)": "(sc E c (add E x y))", "-_E (c x)": "(neg E (sc E c x))", "f c": "(f c)", "g c x": "(g c x)", "g (c x)": "(g (sc E c x))", "c (f d)": "(sc E c (f d))",
                "(All (u : (vec D)) -> (P (c u)))": "(All (u : (vec D)) -> (P (sc D c u)))", "c \\Scaling_E (T x)": "(sc E c (T x))", "(g (c. c x))": "(g (c. (c x)))"}.items():
            with self.subTest(term=term):
                self.gives(f"{head} Thm a : {term} := q ; End ;", f"Schema a {parameters} : {expected} := q ;")
        for term in ("c (g d)", "c (T x)", "c d", "1 (g d)", "(g (v. c v))"):
            with self.subTest(term=term):
                self.refuses(f"{head} Thm a : {term} := q ; End ;", "write \\Scaling")
        self.refuses(f"{head} Thm a : c x y := q ; End ;", "before two terms")
        # the type of x names the outer E, so an inner E is not taken for it
        self.refuses(f"{head} Thm a : (All (E : (Space K)) -> (P (c x))) := q ; End ;", "write \\Scaling")

    def test_a_binder_with_several_variables(self):
        self.gives("Section (A : type) ; Thm a : (All (x y : A) (h : (P x)) -> (Q h y)) := (fn (x y : A) => f (x y) (z. z)) ; End ;",
                   "Schema a (A : type) : (All (x : A) -> (All (y : A) -> (All (h : (P x)) -> (Q h y))))\n"
                   ":= (fn (x : A) => (fn (y : A) => (f (x y) (z. z)))) ;")

    def test_where(self):
        self.gives("Schema a (x : A) : (P b) := (q b c) where b := (f x) and c := (g b) ;",
                   "Schema a (x : A) : (P (f x)) := (q (f x) (g (f x))) ;")
        self.refuses("Schema a (x : A) (y : (P b)) (z : A) : B := c where b := (f z) ;", "z has another meaning here")
        self.refuses("Schema a (x : A) : B := c where x := y ;", "parameter")

    def test_a_constant_that_is_a_function(self):
        text = "Section ;\nlet f := (c) ;\nlet g := c ;\nThm a : (P (f x) f (g x)) := (q (f x)) ;\nEnd ;\n"
        self.assertIn("Thm a : (P ((c) x) c (c x)) := (q ((c) x)) ;", theory_notation.written_out(text, {}, "a.obt")[0])

    def test_a_local_name_is_no_declared_name(self):
        """GitHub #348: `bad : False where False := T` would show a proof of False."""
        said = "False is declared as a symbol or a theorem"
        block = "Type False Formation False : prop ; End ;\n"
        self.refuses(block + "Thm bad : False := t where False := T ;", said)
        self.refuses("Thm bad : False := t where False := T ;\n" + block, said)
        self.refuses(block + "Section (A : type) ; let False := A ; End ;", said)
        self.refuses(block + "Thm a : A := proof let False := T show A by t qed ;", said)
        with self.assertRaisesRegex(theory_notation.NotationError, said):     # declared by a used file
            theory_notation.written_out("Thm bad : False := t where False := T ;", {}, "t.obt", frozenset(["False"]))
        # a Notation block may give 1 its meaning in a field
        self.gives("Type Nat Formation Nat : type ; Introduction 1 : Nat ; End ;\n" + SIGNS +
                   "Section (M : Mon) ; open signs M ; Thm a : (P 1) := t ; End ;",
                   "Type Nat Formation Nat : type ; Introduction 1 : Nat ; End ;\nSchema a (M : Mon) : (P (one M)) := t ;")

    def test_examples(self):
        """Example and Counterexample are theorems about one definition: decision mktd3/examples."""
        head = "abbrevFm D (x : A) := (P x) ;\n"
        self.gives(head + "Example e of D : (D 0) := p ;", head + "Thm e : (D 0) := p ;")
        self.gives(head + "Example e of D (x : A) : (D x) := y where y := (p x) ;", head + "Schema e (x : A) : (D x) := (p x) ;")
        self.gives(head + "Section (K : type) ; let F := (D 0) ; Counterexample e of D : (All (h : F) -> False) := p ; End ;",
                   head + "Schema e (K : type) : (All (h : (D 0)) -> False) := p ;")
        for denied in ("(Not (D 0))", "(Implies (D 0) False)", "(Ex (x : A) -> (Both B (Not (D x))))"):
            self.gives(head + f"Counterexample e of D : {denied} := p ;", head + f"Thm e : {denied} := p ;")
        for denied in ("(D 0)", "(Both (D 0) (Not B))", "(All (h : B) -> (D h))", "(All (h : (D 0)) -> B)"):
            self.refuses(head + f"Counterexample e of D : {denied} := p ;", "does not say")
        self.refuses(head + "Example e of D : (P 0) := p ;", "does not mention D")
        self.refuses(head + "Example e of D (D : A) : (P D) := p ;", "D is a parameter here")
        self.refuses(head + "Example e of C : (C 0) := p ;", "declares this name")
        self.refuses(head + "Example e : (D 0) := p ;", "expected of")
        self.refuses(head + "Example e of D := p ;", "expected :")
        self.assertIn("e", theory_notation.declared_symbols("Example e of D : (D 0) := p ;"))
        kept = "Schema a (Example : A) : (B Example) := (f Example) ;\n"
        self.assertEqual(written(kept), kept)

    def test_every_example_is_of_a_definition(self):
        everything = [str(p) for p in sorted(pathlib.Path(REPO, "texts").rglob("*.obt"))]
        found, wrong = definition_examples.survey(everything, everything)
        self.assertEqual(wrong, [])
        rows = {name: (checked, prose) for name, _, checked, prose in found[os.path.join(REPO, "texts", "common", "nat_addition.obt")]}
        self.assertEqual(rows["nadd"], ([("Example", "two_and_three")], False))

    def test_an_example_of_a_theorem_is_found(self):
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(os.path.realpath(folder), "t.obt")
            with open(path, "w", encoding="utf-8") as f:
                f.write("# Example: one\nabbrevTerm d : A := b ;\nabbrevTerm c : A := d ;\nThm t : A := b ;\n"
                        "Example e of c : (P c) := p ;\nExample g of t : (P t) := p ;\n")
            found, wrong = definition_examples.survey([path], [path])
        self.assertEqual(found[path], [("d", 2, [], True), ("c", 3, [("Example", "e")], False)])
        self.assertEqual(len(wrong), 1)
        self.assertIn("g of t", wrong[0])

    def test_declared_symbols(self):
        self.assertEqual(theory_notation.declared_symbols(
            "Type Pi (A : type) Formation (Pi (x : A) -> A) : type ; Introduction (b(x : A) : A) |- (fn (x : A) => (b x)) : (Pi (x : A) -> A) ;"
            " Elimination (f : (Pi (x : A) -> A)) (a : A) |- (f a) : A ; Computation (u : A) |- (g u) =COMP= u : A ; End ;\n"
            "Const k k : A ; and l (x : A) |- (l x) : A ; Computation k =COMP= (m k) : A ; End ;\n"
            "Axm a : A ; # Thm no : A := x ;\nabbrevFm F (x : A) := (P x) ;"), {"Pi", "fn", "k", "l", "a", "F"})

    def test_no_variable_is_captured(self):
        """A local name means everywhere what it meant where it was declared."""
        head = "Section (K : type) ; let F := (rel K) ; let ex y := (Ex (z : A) -> (R y z)) ; "
        self.refuses(head + "Thm a : (All (K : type) -> F) := p ; End ;", "K has another meaning here")
        self.refuses(head + "Thm a : (All (rel : type) -> F) := p ; End ;", "rel has another meaning here")
        self.refuses(head + "Schema a (K : type) : F := p ; End ;", "declared twice")
        self.gives(head + "Schema a (z : A) : (ex z) := p ; End ;",
                   "Schema a (K : type) (z : A) : (Ex (z1 : A) -> (R z z1)) := p ;")
        # a bound variable hides a local name, as an inner name does elsewhere
        self.gives(head + "Thm a : (All (F : type) -> F) := p ; End ;", "Schema a (K : type) : (All (F : type) -> F) := p ;")

    def test_notation_blocks(self):
        _, notations = theory_notation.written_out(SIGNS, {}, "s.obt")
        text = "Section (N : Ring) (x : A) ; open signs (mon N) ; Thm a : x * 1 = x := p ; End ;"
        self.assertEqual(words(written(text, notations)), words(
            "Schema a (N : Ring) (x : A) : (Id (el (mon N)) (mul (mon N) x (one (mon N))) x) := p ;"))
        self.refuses(text, "no Notation signs")
        self.refuses(SIGNS + SIGNS, "already")
        self.refuses(SIGNS + "Section (N : Ring) ; open signs ; End ;", "1 argument")

    def chain(self, steps):
        return SIGNS + f"Section (M : Mon) ; open signs M ; Schema a (x y z : F) (e : x = y) : x = y := calc {steps} ; End ;"

    def test_calc(self):
        def proof(steps):
            tokens = words(written(self.chain(steps)))
            return " ".join(tokens[len(tokens) - tokens[::-1].index(":="):-1])

        def core(text):
            return " ".join(words(text))
        self.assertEqual(proof("x = y by e"), "e")
        self.assertEqual(proof("y = x by sym e"), core("(eq_sym (el M) x y e)"))
        self.assertEqual(proof("z * x = z * y by e"),
                         core("(eq_map (el M) (el M) (u. (mul M z u)) x y e)"))
        self.assertEqual(proof("z * x = z * y by e at z * x"), "e")
        self.assertEqual(proof("x = y by e = z by f a = x by g"),
                         core("(eq_trans (el M) x y x e (eq_trans (el M) y z x (f a) g))"))
        self.refuses(self.chain("x = x by e"), "same term")
        self.refuses(self.chain("x * z = y * z by e at z"), "does not change a part")
        self.refuses("Section (A : type) ; Thm a : A := calc x = y by e ; End ;", "calc needs")

    def test_scaling_in_a_notation_block(self):
        _, notations = theory_notation.written_out(
            "Notation s (K : Field) ; let S := (num K) ; let (c : S) \\Scaling_E (x : (vec E)) := (sc E c x) ; End ;", {}, "s.obt")
        text = "Section (Z : Cx) (E : (Space (re Z))) ; open s (re Z) ; Schema a (c : S) (x : (vec E)) : (P (c x)) := q ; End ;"
        self.assertEqual(words(written(text, notations)), words(
            "Schema a (Z : Cx) (E : (Space (re Z))) (c : (num (re Z))) (x : (vec E)) : (P (sc E c x)) := q ;"))

    def test_calc_with_an_order(self):
        head = "Section (K : type) ; let x = y := (Id S x y) ; let x <= y := (fle K x y) ; let x < y := (flt K x y) ; Thm t : A := calc "
        for steps, expected in {
                "a <= b by p": "p", "a <= b by p <= c by q": "(fle_trans K a b c p q)", "a < b by p <= c by q": "(flt_le_trans K a b c p q)",
                "a <= b by p < c by q": "(fle_lt_trans K a b c p q)", "a < b by p < c by q": "(flt_le_trans K a b c p (fst q))",
                "a = b by p < c by q": "(fle_lt_trans K a b c (fle_of_eq K a b p) q)",
                "a = b by p = c by q <= d by r": "(fle_trans K a c d (fle_of_eq K a c (eq_trans S a b c p q)) r)",
                "a < b by p = c by sym q": "(flt_le_trans K a b c p (fle_of_eq K b c (eq_sym S c b q)))"}.items():
            with self.subTest(steps=steps):
                self.gives(f"{head} {steps} ; End ;", f"Schema t (K : type) : A := {expected} ;")
        self.refuses("Section (K : type) ; let x <= y := (cut K x y) ; Thm t : A := calc a <= b by p ; End ;", "no theorems for the order")
        self.refuses(f"{head} a <= b by sym p ; End ;", "sym turns an equality around")

    def test_steps(self):
        for steps, expected in {
                "show A by t": "((fn (this : A) => this) t)",
                "take (x y : A) (h : (P x)) show B by t": "(fn (x : A) => (fn (y : A) => (fn (h : (P x)) => ((fn (this : B) => this) t))))",
                "take x y (z : A) assume h show B by t": "(fn (x : _) => (fn (y : _) => (fn (z : A) => (fn (h : _) => ((fn (this : B) => this) t)))))",
                "assume h : A have k : B by f h show C by g k": "(fn (h : A) => ((fn (k : B) => ((fn (this : C) => this) (g k))) (f h)))",
                "let a := (f b) show (P a) by a": "((fn (this : (P (f b))) => this) (f b))",
                "obtain x where h by e show A by (g x h)": "(exists_elim (x. h. ((fn (this : A) => this) (g x h))) e)",
                "obtain (x : X) where h : (P x) by e show A by h":
                    "(exists_elim (x. h. ((fn (typed : X) => ((fn (h : (P x)) => ((fn (this : A) => this) h)) h)) x)) e)",
                "obtain x where h : (P x) and k and l by e show A by (g h k l p)":
                    "(exists_elim (x. p1. ((fn (h : (P x)) => ((fn (this : A) => this) (g h (fst (snd p1)) (snd (snd p1)) p))) (fst p1))) e)",
                # both names the parts that it proves, so the statement is not written a second time
                "show (Both A (Both B C)) by p and q and r": "(both A (Both B C) p (both B C q r))",
                "show (And (h : A) * (P h)) by p and q": "((fn (this : (And (h : A) * (P h))) => this) (pair (h. (P h)) p q))",
                "show (Exists (x : X) * (Both (P x) A)) with t by p and q":
                    "((fn (this : (Exists (x : X) * (Both (P x) A))) => this) (exists_intro (x. (Both (P x) A)) t (both (P t) A p q)))"}.items():
            with self.subTest(steps=steps):
                self.gives(f"Thm t0 : Z := proof {steps} qed ;", f"Thm t0 : Z := {expected} ;")
        self.gives("Thm a : A := proof have h : B by proof assume k : C show B by k qed show A by h qed ;",
                   "Thm a : A := ((fn (h : B) => ((fn (this : A) => this) h)) (fn (k : C) => ((fn (this : B) => this) k))) ;")

    def test_steps_that_are_refused(self):
        for steps, message in {
                "have h : A by t": "expected assume or have", "show A by p and q": "is not written as (Both A B)", "show A with t by p": "is not written as (Exists",
                "take show A by t": "expected (x : A) or a name", "obtain x where x by e show A by t": "two of the names", "show A by t show A by t": "expected qed"}.items():
            with self.subTest(steps=steps):
                self.refuses(f"Thm a : Z := proof {steps} qed ;", message)

    def test_step_words_are_names_elsewhere(self):
        text = "Thm a : (take proof) := (show qed) ;\nThm b : A := proof ;\n"
        self.assertEqual(written(text), text)
        self.gives("Section (A : type) ; Thm a : A := (have take with) ; End ;", "Schema a (A : type) : A := (have take with) ;")

    def test_the_type_checker_reads_the_formula_of_a_step(self):
        """A formula that its reason does not prove is refused, in each kind of step."""
        head = (f'use "{FIELD}";\nSection (K : OrderedField) (P Q : (Pi (x : (rel (ring K))) -> prop)) (e : (Exists (x : (rel (ring K))) * (Both (P x) (Q x)))) ;\n'
                "open field_signs K ;\nSchema new (x y : F) (l : x < y) : (Exists (x : F) * (Q x)) := proof ")
        good = "obtain (z : F) where p : (P z) and q : (Q z) by e have m : x < y by calc x < y by l <= y by fle_refl K y show (Exists (x : F) * (Q x)) with z by q qed ;\nEnd ;\n"
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "t.obt")
            for old, new in (("", ""), ("p : (P z)", "p : (Q z)"), ("(z : F)", "(z : Nat)"), ("m : x < y", "m : y < x"), ("with z by q", "with z by p"), ("with z", "with y")):
                with self.subTest(new=new), open(path, "w", encoding="utf-8") as f:
                    f.write(head + good.replace(old, new, 1))
                problems = [b["problem"] for b in obt_verdicts(path)]
                (self.assertEqual if not old else self.assertNotEqual)(problems, [None])

    def test_by_algebra(self):
        """What the laws of a ring or a group give is proved; anything else is refused before the check."""
        head = f'use "{SPACE}";\nSection (K : OrderedField) (E : NormedSpace K) ;\nopen normed_signs K ;\nSchema new (a b c : Scalar) (x y z : Vec E) : '
        right = ["(a - b) * (a + b) + b * b = a * a", "(a + b) * (a + b + c) = a * a + (b * a + a * b) + b * b + c * (b + a)", "a - (a - b) - b = 0", "- (a * 0) = 0 * b",
                 "1 * a + (-1) * a = 0", "(-a) * (-b) * 1 = b * a", "-(-a) - 0 = a", "|b * a + 0| = |a * b|", "0 * a = 0 * b", "(1 + 1) * (a + b) = a + b + b + a",
                 "x +_E y -_E (z +_E x) =_E y -_E z", "|x +_E (y -_E x)|_E = |y|_E", "a \\Scaling_E x +_E y =_E y +_E a \\Scaling_E x", "(rsquare Ring (a - b)) = (b - a) * (b - a)"]
        wrong = ["a + b = a", "a * b = a * c", "a * a = a", "x +_E y =_E x", "|a| = a", "a + a = 0"]
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "t.obt")
            # [WHY] One file for all of them: each check loads the type checker anew.
            schemas = [head.replace("Schema new", f"Schema new{i}{kind}").split("Schema", 1)[1] + f"{statement} := {proof} ;\n" for i, statement in enumerate(right)
                       for kind, proof in (("c", f"calc {statement} by algebra"), ("h", f"proof have h : {statement} by algebra show {statement} by h qed"))]
            with open(path, "w", encoding="utf-8") as f:
                f.write(head.split("Schema", 1)[0] + "".join("Schema" + s for s in schemas) + "End ;\n")
            self.assertEqual({b["block"]: b["problem"] for b in obt_verdicts(path)}, {f"new{i}{kind}": None for i in range(len(right)) for kind in "ch"})
            for statement in wrong:
                with self.subTest(statement=statement), open(path, "w", encoding="utf-8") as f:
                    f.write(f"{head}{statement} := calc {statement} by algebra ;\nEnd ;\n")
                self.assertIn("by algebra: ", obt_verdicts(path)[0]["problem"])

    def test_algebra_is_a_name_elsewhere(self):
        self.gives("Section (algebra : (P a)) ; Thm a : (Q algebra) := algebra ; End ;", "Schema a (algebra : (P a)) : (Q algebra) := algebra ;")
        self.refuses(SIGNS + "Section (M : Mon) ; open signs M ; Schema a (x : F) : x = 1 := calc x = 1 by sym algebra ; End ;", "without sym")
        self.refuses(SIGNS + "Section (M : Mon) ; open signs M ; Schema a (x : F) : x = 1 := calc x = 1 by algebra ; End ;", "is a sum, a difference or a product")

    def test_errors_name_the_place(self):
        self.refuses("Section (A : type) ;\nThm a : A := ;\nEnd ;", "t.obt, line 2: expected a term")
        self.refuses("Section (A : type) ;\nThm a : A := b ;", "expected End ;")
        self.refuses("Section (A : type) ; Type T Formation T : type ; End ; End ;", "expected Schema")

    def test_the_type_checker_decides(self):
        """A wrong step is refused by the type checker, and a file sees the Notation blocks of the files it uses."""
        with tempfile.TemporaryDirectory() as folder:
            def verdict(name, proof):
                path = os.path.join(folder, name)
                with open(path, "w", encoding="utf-8") as f:
                    f.write(f'use "{os.path.relpath(FIELD, folder)}";\nSection (K : OrderedField) ;\nopen field_signs K ;\n'
                            f"Schema new (x y : F) (e : x = y) : 1 * x = y :=\n  calc 1 * x = x by {proof} = y by e ;\nEnd ;\n")
                return obt_verdicts(path)
            self.assertEqual([b["problem"] for b in verdict("right.obt", "rone_left R x")], [None])
            self.assertIsNotNone(verdict("wrong.obt", "rone_left R y")[0]["problem"])
            refused = verdict("unread.obt", "")
            self.assertIn("line 5: expected a term", refused[0]["problem"])

    def test_the_viewer(self):
        with open(FIELD, encoding="utf-8") as f:
            text = f.read()
        self.assertEqual("".join(t[1] for t in view_obt.read_tokens(text)), text)
        page = view_obt.page(view_obt.lines_of(text, True), "f.obt", True, None, view_obt.links_of(FIELD, text, True))
        places = view_obt.declarations(text)
        self.assertIn("field_signs", places)
        row = next(line for line in page.split("\n") if "fmul_cancel</span>" in line)
        self.assertIn('<a href="commutative_ring.html#L', row)     # F, from the signs of the ring
        self.assertRegex(row, '<a class="mark" href="commutative_ring.html#L[0-9]+">≠</a>')     # the sign, from its Notation
        self.assertIn('<span class="keyword">calc</span>', page)


if __name__ == "__main__":
    unittest.main()
