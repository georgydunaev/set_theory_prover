#!/usr/bin/env python3
"""
tests/test_true_vs_false_mk_statements.py — Definitive Curry-Howard / HOL4-Style
Verification Suite for Theorems vs. Unprovable Propositions in the Obelisk Compiler.

Verifies:
  1. Formulas of MK/NBG are TYPES (`NBGCompiler.Type`). Defining a formula
     (`formula F = ...;`) only defines a well-formed type (even if the formula is
     not valid or unprovable) — it NEVER proves the formula.
  2. Proofs are TERMS (`NBGCompiler.Expr`) constructed strictly from the closed
     set of kernel primitives (`fn`, `Lam`, `tapp`, `pack`, `unpack`, `pair`,
     `fst`, `snd`, `inl`, `inr`, `case`, `abort`, `dne`, `lem`, `refl`, `sym`,
     `trans`, `rewrite`, `compr`, `ext`, `heredity`, `dunaev_proj`).
  3. Theorems have valid proof terms that compile deterministically.
  4. Unprovable / refutable (syntactically well-formed) formulas CANNOT be inhabited:
     any candidate bogus proof term is algorithmically and deterministically
     rejected by the compiler.

   Tests 10-13 (Ticket 692 — class intersection associativity and
   distributivity over union) were authored by autonomous worker model
   `opencode/glm-5.3-flash-free` (Capability Tier 1, Verified Win Rate 74.2%).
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


def compile_surface_in_polyml(surface_code: str, timeout: int = 100) -> tuple[bool, str]:
    poly_bin = get_poly_bin()
    if not poly_bin:
        raise RuntimeError("Poly/ML binary not found")
    escaped = (
        surface_code.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
    )
    sml_script = f"""
PolyML.use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
PolyML.use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
PolyML.use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_compiler.ML')}";
PolyML.use "{os.path.join(PROGRAM_DIR, 'mktd3/nbg/nbg_surface_compiler.ML')}";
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
        """Provable MK/NBG theorems written using kernel primitives compile cleanly."""
        src = """
        theory NBG_Predicative;

        formula EmptyHasNoElements = forall z:Class. z in { x | Bot } -> Bot;

        formula DOPairProjSpec =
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
        self.assertTrue(ok, f"Expected provable MK/NBG theorems to compile, got:\n{out}")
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
        """Refutable proposition: exists y:Set. y = { x | x in x -> Bot } must be rejected by SetSort guard."""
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
        """Refutable proposition: forall X:Class. Set(X) via SetSort instantiation on X:Class must be rejected."""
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
        """Refutable proposition: { x | Top } in { x | Top } (V in V) without Set(V) must be rejected."""
        src = """
        theory NBG_Predicative;
        theorem false_v_in_v : { x | Top } in { x | Top } =
          (snd(compr(x. Top, { x | Top })) pair(unit, unit));
        """
        ok, out = compile_surface_in_polyml(src)
        self.assertFalse(ok, "Attempting to prove V in V without Set(V) must be rejected!")
        self.assertIn("Type mismatch in application", out)

    def test_06_reject_false_membership_symmetry(self):
        """Refutable proposition: forall A:Class. forall B:Class. A in B -> B in A must be rejected."""
        src = """
        theory NBG_Predicative;
        theorem false_in_sym : forall A:Class. forall B:Class. A in B -> B in A =
          Lam (A:Class) => Lam (B:Class) => fn (h : A in B) => h;
        """
        ok, out = compile_surface_in_polyml(src)
        self.assertFalse(ok, "False membership symmetry must be rejected!")
        self.assertIn("proof type mismatch", out)

    def test_07_reject_false_reverse_quantifier_swap_eigenvariable_escape(self):
        """Refutable proposition: (forall x:Set. exists y:Set. x in y) -> (exists y:Set. forall x:Set. x in y)."""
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
        """Refutable proposition: a Dunaev tagged pair of arbitrary class variables packed
        into a SetSort existential must be rejected by the SetSort guard. This is
        the Kuratowski-flavored move that Ticket 694's guide distinguishes
        from the SetSort-free `dunaev_proj` kernel axiom
        (`examples/true_and_false_mk_guide.mktd3`, Part III, REJECTED #5)."""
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

    def test_10_intersection_associativity_compiles(self):
        """Theorem (Ticket 692): class intersection associativity at the
        membership level — ((z in A /\\ z in B) /\\ z in C) -> (z in A /\\
        (z in B /\\ z in C)) — and its converse, both via pure conjunction
        rearrangement proof terms (`pair`/`fst`/`snd`), exactly as
        `examples/true_and_false_mk_guide.mktd3` Part II, Theorems 6 and 7."""
        src = """
        theory NBG_Predicative;
        theorem thm_inter_assoc : forall z:Class. forall A:Class. forall B:Class. forall C:Class.
          ((z in A /\\ z in B) /\\ z in C) -> (z in A /\\ (z in B /\\ z in C)) =
          Lam (z:Class) =>
            Lam (A:Class) =>
              Lam (B:Class) =>
                Lam (C:Class) =>
                  fn (h : (z in A /\\ z in B) /\\ z in C) =>
                    pair(fst(fst(h)), pair(snd(fst(h)), snd(h)));
        theorem thm_inter_assoc_reverse : forall z:Class. forall A:Class. forall B:Class. forall C:Class.
          (z in A /\\ (z in B /\\ z in C)) -> ((z in A /\\ z in B) /\\ z in C) =
          Lam (z:Class) =>
            Lam (A:Class) =>
              Lam (B:Class) =>
                Lam (C:Class) =>
                  fn (h : z in A /\\ (z in B /\\ z in C)) =>
                    pair(pair(fst(h), fst(snd(h))), snd(snd(h)));
        """
        ok, out = compile_surface_in_polyml(src)
        self.assertTrue(ok, f"Expected intersection associativity theorems to compile, got:\n{out}")
        self.assertIn("COMPILE_OK:2", out)

    def test_11_intersection_distributivity_over_union_compiles(self):
        """Theorem (Ticket 692): intersection distributes over union at
        the membership level — (z in (A u B) /\\ z in C) -> ((z in A /\\ z in C)
        \\/ (z in B /\\ z in C)) and its converse — via the `compr` membership
        interface (binary union unfolds to `{ v | v in A \\/ v in B }`), with
        `heredity` discharging `Set(z)` in the converse direction, exactly as
        `examples/true_and_false_mk_guide.mktd3` Part II, Theorems 8 and 9."""
        src = """
        theory NBG_Predicative;
        theorem thm_inter_distrib_union : forall z:Class. forall A:Class. forall B:Class. forall C:Class.
          (z in (A u B) /\\ z in C) -> ((z in A /\\ z in C) \\/ (z in B /\\ z in C)) =
          Lam (z:Class) =>
            Lam (A:Class) =>
              Lam (B:Class) =>
                Lam (C:Class) =>
                  fn (h : z in (A u B) /\\ z in C) =>
                    case (snd((fst(compr(x. x in A \\/ x in B, z)) fst(h)))) of
                      inl hA => inl(pair(hA, snd(h)), (z in B) /\\ z in C)
                    | inr hB => inr(pair(hB, snd(h)), (z in A) /\\ z in C);
        theorem thm_inter_distrib_union_reverse : forall z:Class. forall A:Class. forall B:Class. forall C:Class.
          ((z in A /\\ z in C) \\/ (z in B /\\ z in C)) -> (z in (A u B) /\\ z in C) =
          Lam (z:Class) =>
            Lam (A:Class) =>
              Lam (B:Class) =>
                Lam (C:Class) =>
                  fn (h : (z in A /\\ z in C) \\/ (z in B /\\ z in C)) =>
                    case h of
                      inl hAC =>
                        pair(snd(compr(x. x in A \\/ x in B, z))
                               pair(heredity(z, A) fst(hAC), inl(fst(hAC), z in B)),
                             snd(hAC))
                    | inr hBC =>
                        pair(snd(compr(x. x in A \\/ x in B, z))
                               pair(heredity(z, B) fst(hBC), inr(fst(hBC), z in A)),
                             snd(hBC));
        """
        ok, out = compile_surface_in_polyml(src)
        self.assertTrue(ok, f"Expected intersection distributivity theorems to compile, got:\n{out}")
        self.assertIn("COMPILE_OK:2", out)

    def test_12_reject_false_union_left_elimination(self):
        """Refutable proposition (Ticket 692 companion): z in (A u B) -> z in A must be
        rejected. The `compr` sandwich only yields the DISJUNCTION
        `z in A \\/ z in B` together with `Set(z)`; a bogus proof term that
        (dishonestly) hands the disjunction itself to the A-comprehension is
        deterministically rejected by the kernel typechecker — mirroring
        `examples/true_and_false_mk_guide.mktd3` Part II, Theorems 8-9 where the
        honest route goes through `case` (disjunction elimination)."""
        src = """
        theory NBG_Predicative;
        theorem false_union_left_elim : forall A:Class. forall B:Class. forall z:Class.
          z in (A u B) -> z in A =
          Lam (A:Class) =>
            Lam (B:Class) =>
              Lam (z:Class) =>
                fn (h : z in (A u B)) =>
                  snd(compr(x. x in A, z))
                    pair(fst(fst(compr(x. x in A \\/ x in B, z)) h),
                         snd(fst(compr(x. x in A \\/ x in B, z)) h));
        """
        ok, out = compile_surface_in_polyml(src)
        self.assertFalse(ok, "False union left-elimination must be rejected!")
        self.assertIn("Type mismatch in application", out)

    def test_13_compile_full_mk_guide_with_ticket692_theorems(self):
        """The curated guide `examples/true_and_false_mk_guide.mktd3` must compile
        end-to-end with all 9 verified theorems, including the Ticket 692
        intersection associativity (Theorems 6-7) and distributivity
        (Theorems 8-9) proof terms."""
        guide_path = os.path.join(REPO_DIR, "examples", "true_and_false_mk_guide.mktd3")
        with open(guide_path, "r", encoding="utf-8") as f:
            src = f.read()
        # Strip non-ASCII characters (e.g. occasionally used unicode dashes in
        # comment prose): they are comment-only, and the Poly/ML string-literal
        # transport used by compileSurfaceString rejects byte sequences > 0x7F.
        src = src.encode("ascii", "ignore").decode("ascii")
        # The source is compiled as a string, so a used file is named by its full path.
        src = src.replace('use "', f'use "{os.path.dirname(guide_path)}/')
        ok, out = compile_surface_in_polyml(src)
        self.assertTrue(ok, f"Expected the full MK guide to compile, got:\n{out}")
        self.assertIn("COMPILE_OK:12", out)
        for thm_name in (
            "thm_union_comm",
            "thm_demorgan_union_forward",
            "thm_demorgan_union_reverse",
            "thm_inter_assoc",
            "thm_inter_assoc_reverse",
            "thm_inter_distrib_union",
            "thm_inter_distrib_union_reverse",
        ):
            self.assertNotIn(f"Theorem '{thm_name}' proof type mismatch", out)

    def test_14_reject_ordinal_class_on_in_set_sort_quantifiers(self):
        """Ticket 693: Reject instantiating SetSort quantifiers (ETApp / EPack)
        with proper class On (the class of all ordinals, Burali-Forti paradox)."""
        src_etapp = """
        theory NBG_Predicative;
        theorem bad_on_forall_inst :
          (forall (x:Set). x = x) -> On = On =
          fn (h : forall (x:Set). x = x) => tapp(h, On);
        """
        ok1, out1 = compile_surface_in_polyml(src_etapp)
        self.assertFalse(ok1, "Compiler must reject SetSort universal instantiation with On (ETApp)")
        self.assertIn("Sort violation in ETApp", out1)
        self.assertIn("On", out1)

        src_epack = """
        theory NBG_Predicative;
        theorem bad_on_exists_pack :
          exists (y:Set). y = On =
          pack(On, refl(On), exists (y:Set). y = On);
        """
        ok2, out2 = compile_surface_in_polyml(src_epack)
        self.assertFalse(ok2, "Compiler must reject SetSort existential packing with On (EPack)")
        self.assertIn("Sort violation in EPack", out2)
        self.assertIn("On", out2)

    def test_15_ticket_684_boolean_class_identities_and_demorgan(self):
        """Ticket 684: NBG proof terms for binary union commutativity
        and De Morgan class laws compile cleanly using kernel primitives."""
        src = """
        theory NBG_Predicative;
        theorem thm_union_comm : forall (z:Class). forall (A:Class). forall (B:Class).
          (z in A \\/ z in B) -> (z in B \\/ z in A) =
          Lam (z:Class) =>
            Lam (A:Class) =>
              Lam (B:Class) =>
                fn (h : z in A \\/ z in B) =>
                  case h of
                    inl hA => inr(hA, z in B)
                  | inr hB => inl(hB, z in A);

        theorem thm_demorgan_union_forward : forall (z:Class). forall (A:Class). forall (B:Class).
          ((z in A \\/ z in B) -> Bot) -> ((z in A -> Bot) /\\ (z in B -> Bot)) =
          Lam (z:Class) =>
            Lam (A:Class) =>
              Lam (B:Class) =>
                fn (hNotUnion : (z in A \\/ z in B) -> Bot) =>
                  pair(fn (hA : z in A) => (hNotUnion inl(hA, z in B)),
                       fn (hB : z in B) => (hNotUnion inr(hB, z in A)));

        theorem thm_demorgan_union_reverse : forall (z:Class). forall (A:Class). forall (B:Class).
          ((z in A -> Bot) /\\ (z in B -> Bot)) -> ((z in A \\/ z in B) -> Bot) =
          Lam (z:Class) =>
            Lam (A:Class) =>
              Lam (B:Class) =>
                fn (hPair : (z in A -> Bot) /\\ (z in B -> Bot)) =>
                  fn (hUnion : z in A \\/ z in B) =>
                    case hUnion of
                      inl hA => (fst(hPair) hA)
                    | inr hB => (snd(hPair) hB);
        """
        ok, out = compile_surface_in_polyml(src)
        self.assertTrue(ok, f"Expected Ticket 684 theorems to compile, got:\n{out}")
        self.assertIn("COMPILE_OK:3", out)

    def test_16_ticket_7442_mk_class_comprehension_quantifier_bounds(self):
        """Ticket 7442: Validate quantifier bound parsing in class comprehension:
        Set-bounded quantification inside { x | ... } compiles in NBG_Predicative,
        whereas Class-bounded quantification inside { x | ... } requires MKTD3."""
        src_nbg_pred = """
        theory NBG_Predicative;
        theorem thm_predicative_set_bound_compr :
          forall (z:Class). (z in { x | forall (y:Set). x in y -> x in y } ->
            (Set(z) /\\ (forall (y:Set). z in y -> z in y))) =
          Lam (z:Class) => fst(compr(x. forall (y:Set). x in y -> x in y, z));
        """
        ok_nbg, out_nbg = compile_surface_in_polyml(src_nbg_pred)
        self.assertTrue(ok_nbg, f"Expected Set-bounded comprehension in NBG_Predicative to compile:\n{out_nbg}")
        self.assertIn("COMPILE_OK:1", out_nbg)

        src_mktd3 = """
        theory MKTD3;
        theorem thm_impredicative_class_bound_compr :
          forall (z:Class). (z in { x | forall (Y:Class). x in Y -> x in Y } ->
            (Set(z) /\\ (forall (Y:Class). z in Y -> z in Y))) =
          Lam (z:Class) => fst(compr(x. forall (Y:Class). x in Y -> x in Y, z));
        """
        ok_mk, out_mk = compile_surface_in_polyml(src_mktd3)
        self.assertTrue(ok_mk, f"Expected Class-bounded comprehension in MKTD3 to compile:\n{out_mk}")
        self.assertIn("COMPILE_OK:1", out_mk)

    def test_17_ticket_7441_proof_telemetry_logging(self):
        """Ticket 7441: Verify obelisk_cli.py check logs duration, theorem_name, and status to devsessions/proof_telemetry.jsonl."""
        import json
        cli_path = os.path.join(REPO_DIR, "obelisk_cli.py")
        proc = subprocess.run(
            [sys.executable, cli_path, "check", "proofEmptyClassNoElements", "--json"],
            cwd=REPO_DIR,
            capture_output=True,
            text=True,
            timeout=100,
        )
        self.assertEqual(proc.returncode, 0, f"obelisk_cli.py check failed:\n{proc.stderr}")
        telemetry_path = os.path.join(REPO_DIR, "devsessions", "proof_telemetry.jsonl")
        self.assertTrue(os.path.isfile(telemetry_path), "Expected devsessions/proof_telemetry.jsonl to exist")
        with open(telemetry_path, "r", encoding="utf-8") as f:
            lines = [ln.strip() for ln in f if ln.strip()]
        self.assertGreater(len(lines), 0)
        last_rec = json.loads(lines[-1])
        self.assertEqual(last_rec.get("theorem_name"), "proofEmptyClassNoElements")
        self.assertTrue(last_rec.get("success"))
        self.assertIsInstance(last_rec.get("seconds"), (int, float))


if __name__ == "__main__":
    unittest.main()
