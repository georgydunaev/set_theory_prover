#!/usr/bin/env python3
"""
tests/test_true_vs_false_mk_statements.py — Definitive Curry-Howard / HOL4-Style
Verification Suite for True vs. False MK/NBG Statements in the Obelisk Compiler.

Verifies the core mathematical principle mandated by the user:
  1. Formulas of MK/NBG are TYPES (`NBGCompiler.Type`). Defining a formula
     (`formula F = ...;`) only defines a well-formed type (even if the formula is
     mathematically false) — it NEVER proves the formula.
  2. Proofs are TERMS (`NBGCompiler.Expr`) constructed strictly from the closed
     set of kernel primitives (`fn`, `Lam`, `tapp`, `pack`, `unpack`, `pair`,
     `fst`, `snd`, `inl`, `inr`, `case`, `abort`, `dne`, `lem`, `refl`, `sym`,
     `trans`, `rewrite`, `compr`, `ext`, `heredity`, `dunaev_proj`).
  3. True MK/NBG statements have valid proof terms that compile deterministically.
  4. False (but syntactically well-formed) MK/NBG statements CANNOT be inhabited:
     any candidate bogus proof term is algorithmically and deterministically
     rejected by the compiler.
"""

import os
import subprocess
import sys
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
TOOLS_DIR = os.path.join(REPO_DIR, "tools")
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)

from run_ml_safe import get_poly_bin


def compile_surface_in_polyml(surface_code: str, timeout: int = 20) -> tuple[bool, str]:
    poly_bin = get_poly_bin()
    if not poly_bin:
        raise RuntimeError("Poly/ML binary not found")
    escaped = (
        surface_code.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
    )
    sml_script = f"""
PolyML.use "{os.path.join(PROGRAM_DIR, 'nbg_compiler.ML')}";
PolyML.use "{os.path.join(PROGRAM_DIR, 'nbg_surface_compiler.ML')}";
val res = NBGSurfaceCompiler.compileSurfaceString "{escaped}";
val _ = case res of
    NBGSurfaceCompiler.SurfaceCompileSuccess {{ verifiedTheorems, ... }} =>
      (print ("COMPILE_OK:" ^ Int.toString (List.length verifiedTheorems) ^ "\\n");
       OS.Process.exit OS.Process.success)
  | NBGSurfaceCompiler.SurfaceCompileFailure err =>
      (print ("COMPILE_REJECTED:" ^ err ^ "\\n");
       OS.Process.exit OS.Process.success);
"""
    proc = subprocess.run(
        [poly_bin, "-q", "--error-exit"],
        input=sml_script,
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    out = proc.stdout + "\n" + proc.stderr
    if "COMPILE_OK:" in out:
        return True, out
    return False, out


class TestTrueVsFalseMKStatements(unittest.TestCase):
    def test_01_true_mk_nbg_statements_compile_successfully(self):
        """True MK/NBG theorems written using kernel primitives compile cleanly."""
        src = """
        theory NBG_Predicative;

        formula EmptyHasNoElements = forall z:Class. z in { x | Bot } -> Bot;

        formula DunaevPairProjSpec =
          forall A:Class. forall B:Class. pr1([A, B]_D) = A /\\ pr2([A, B]_D) = B;

        theorem thm_empty_no_elements : forall z:Class. z in { x | Bot } -> Bot =
          Lam (z:Class) =>
            fn (hIn : z in { x | Bot }) =>
              snd((fst(compr(x. Bot, z)) hIn));

        theorem thm_russell_not_set : Set({ x | x in x -> Bot }) -> Bot =
          fn (hSetR : Set({ x | x in x -> Bot })) =>
            ((fn (hNotIn : { x | x in x -> Bot } in { x | x in x -> Bot } -> Bot) =>
               (hNotIn (snd(compr(x. x in x -> Bot, { x | x in x -> Bot })) pair(hSetR, hNotIn))))
             (fn (hIn : { x | x in x -> Bot } in { x | x in x -> Bot }) =>
               (snd((fst(compr(x. x in x -> Bot, { x | x in x -> Bot })) hIn)) hIn)));

        theorem thm_dunaev_proj : forall A:Class. forall B:Class. pr1([A, B]_D) = A /\\ pr2([A, B]_D) = B =
          Lam (A:Class) => Lam (B:Class) => dunaev_proj(A, B);

        theory MK_Impredicative;

        theorem thm_mk_impredicative_compr :
          forall z:Class. (z in { x | forall Y:Class. x in Y -> x in Y } ->
            (Set(z) /\\ (forall Y:Class. z in Y -> z in Y))) =
          Lam (z:Class) => fst(compr(x. forall Y:Class. x in Y -> x in Y, z));
        """
        ok, out = compile_surface_in_polyml(src)
        self.assertTrue(ok, f"Expected true MK/NBG theorems to compile, got:\n{out}")
        self.assertIn("COMPILE_OK:4", out)

    def test_02_formula_definition_is_not_a_proof_term(self):
        """Defining a formula (Type) must never allow using that formula name as a proof term."""
        src = """
        theory NBG_Predicative;
        formula FalseClaim = Set({ x | x in x -> Bot });
        theorem bogus_proof : Set({ x | x in x -> Bot }) = FalseClaim;
        """
        ok, out = compile_surface_in_polyml(src)
        self.assertFalse(ok, "Using a formula definition as a proof term must be rejected!")
        self.assertIn("Cannot use formula definition 'FalseClaim", out)

    def test_03_reject_false_russell_class_packed_as_set(self):
        """False statement: exists y:Set. y = { x | x in x -> Bot } must be rejected by SetSort guard."""
        src = """
        theory NBG_Predicative;
        theorem false_russell_is_set_witness :
          exists y:Set. y = { x | x in x -> Bot } =
          pack({ x | x in x -> Bot }, refl({ x | x in x -> Bot }), exists y:Set. y = { x | x in x -> Bot });
        """
        ok, out = compile_surface_in_polyml(src)
        self.assertFalse(ok, "Packing the Russell proper class into a SetSort existential must be rejected!")
        self.assertIn("Sort violation in EPack", out)

    def test_04_reject_false_every_class_is_a_set(self):
        """False statement: forall X:Class. Set(X) via SetSort instantiation on X:Class must be rejected."""
        src = """
        theory NBG_Predicative;
        theorem helper_set_refl : forall x:Set. x = x =
          Lam (x:Set) => refl(x);
        theorem false_instantiate_set_with_proper_class :
          forall X:Class. X = X =
          Lam (X:Class) => tapp(helper_set_refl, X);
        """
        ok, out = compile_surface_in_polyml(src)
        self.assertFalse(ok, "Instantiating a SetSort quantifier with an unverified ClassSort variable must be rejected!")
        self.assertIn("Sort violation in ETApp", out)

    def test_05_reject_false_universal_class_self_membership(self):
        """False statement: { x | Top } in { x | Top } (V in V) without Set(V) must be rejected."""
        src = """
        theory NBG_Predicative;
        theorem false_v_in_v : { x | Top } in { x | Top } =
          (snd(compr(x. Top, { x | Top })) pair(unit, unit));
        """
        ok, out = compile_surface_in_polyml(src)
        self.assertFalse(ok, "Attempting to prove V in V without Set(V) must be rejected!")
        self.assertIn("Type mismatch in application", out)

    def test_06_reject_false_membership_symmetry(self):
        """False statement: forall A:Class. forall B:Class. A in B -> B in A must be rejected."""
        src = """
        theory NBG_Predicative;
        theorem false_in_sym : forall A:Class. forall B:Class. A in B -> B in A =
          Lam (A:Class) => Lam (B:Class) => fn (h : A in B) => h;
        """
        ok, out = compile_surface_in_polyml(src)
        self.assertFalse(ok, "False membership symmetry must be rejected!")
        self.assertIn("proof type mismatch", out)

    def test_07_reject_false_reverse_quantifier_swap_eigenvariable_escape(self):
        """False statement: (forall x:Set. exists y:Set. x in y) -> (exists y:Set. forall x:Set. x in y)."""
        src = """
        theory NBG_Predicative;
        theorem false_quantifier_swap :
          (forall x:Set. exists y:Set. x in y) -> (exists y:Set. forall x:Set. x in y) =
          fn (h : forall x:Set. exists y:Set. x in y) =>
            Lam (x:Set) =>
              unpack tapp(h, x) as (y0, hy0) in_let
                pack(y0, hy0, exists y:Set. x in y);
        """
        ok, out = compile_surface_in_polyml(src)
        self.assertFalse(ok, "False reverse quantifier swap must be rejected!")
        self.assertIn("proof type mismatch", out)

    def test_08_reject_impredicative_comprehension_in_stage1_nbg(self):
        """Stage I NBG_Predicative must reject class quantification inside comprehension."""
        src = """
        theory NBG_Predicative;
        theorem illegal_impredicative_in_nbg :
          forall z:Class. (z in { x | forall Y:Class. x in Y } -> (Set(z) /\\ (forall Y:Class. z in Y))) =
          Lam (z:Class) => fst(compr(x. forall Y:Class. x in Y, z));
        """
        ok, out = compile_surface_in_polyml(src)
        self.assertFalse(ok, "Impredicative comprehension in Stage I NBG_Predicative must be rejected!")
        self.assertIn("NBG Predicative Comprehension violation", out)

    def test_09_reject_packing_dunaev_tagged_pair_as_set(self):
        """False statement: a Dunaev tagged pair of arbitrary class variables packed
        into a SetSort existential must be rejected by the SetSort guard. This is
        the Kuratowski-flavored move that Ticket 694's guide distinguishes
        from the SetSort-free `dunaev_proj` kernel axiom
        (`examples/true_and_false_mk_guide.nbg`, Part III, REJECTED #5)."""
        src = """
        theory NBG_Predicative;
        theorem bad_dunaev_pair_as_set :
          forall A:Class. forall B:Class. exists y:Set. y = [A, B]_D =
          Lam (A:Class) =>
            Lam (B:Class) =>
              pack([A, B]_D, refl([A, B]_D), exists y:Set. y = [A, B]_D);
        """
        ok, out = compile_surface_in_polyml(src)
        self.assertFalse(ok, "Packing [A, B]_D on class variables into a SetSort existential must be rejected!")
        self.assertIn("Sort violation in EPack", out)
        self.assertIn("[A, B]_D", out)


if __name__ == "__main__":
    unittest.main()
