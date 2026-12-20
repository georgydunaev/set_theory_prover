#!/usr/bin/env python3
"""
Unit test suite verifying the rewritten Unified Obelisk CLI (`obelisk_cli.py` / `./obelisk`)
backed by native Poly/ML 5.7.1 (Ticket TKT-634).
"""

import json
import os
import shutil
import subprocess
import sys
import unittest
import tempfile
from pathlib import Path

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
OBELISK_CLI = os.path.join(REPO_DIR, "obelisk_cli.py")
NBG_PROGRAMS = os.path.join(REPO_DIR, "program", "mktd3", "examples", "verified_proofs_of.mktd3")


class TestObeliskCLI(unittest.TestCase):
    def test_extracted_witness_matches_interpreter_on_runtime_inputs(self):
        source = Path(REPO_DIR, "examples/bootstrap/extraction.odl")
        cli = [sys.executable, OBELISK_CLI]
        code = subprocess.check_output([*cli, "extract", source, "certifiedAdd"], text=True)
        for args, expected in ((["0", "7"], "7"), (["3", "8"], "11")):
            with self.subTest(args=args):
                interpreted = subprocess.check_output([*cli, "interpret", source, "certifiedAdd", *args], text=True)
                self.assertEqual(interpreted.strip(), expected)
        with tempfile.TemporaryDirectory() as work:
            artifact = Path(work, "standalone.sml")
            subprocess.run([*cli, "extract", source, "certifiedAdd", "-o", artifact], check=True)
            self.assertEqual(artifact.read_text(), code)
            artifact.write_text(code + """
fun rejects f = (f (); raise Fail "accepted negative Nat") handle Domain => ();
val _ = rejects (fn () => obeliskEntry 0 (~1));
val _ = rejects (fn () => obeliskEntry (~1) 0);
val _ = if obeliskEntry 0 100000000000000000000 = 100000000000000000000 then ()
        else raise Fail "IntInf input truncated";
""")
            subprocess.run(["poly", "--script", artifact], cwd=work, check=True, timeout=100)
            artifact.write_text(code + "\nval _ = runObelisk (List.drop (CommandLine.arguments (), 2));\n")
            for args in (["0", "7"], ["3", "8"], ["1"], ["2", "3x"], ["~1", "3"]):
                with self.subTest(native_arguments=args):
                    result = subprocess.run(["poly", "--script", artifact, *args], cwd=work,
                                            capture_output=True, text=True, timeout=100)
                    if len(args) == 2 and all(n.isdecimal() for n in args):
                        self.assertEqual(result.returncode, 0, result.stderr)
                        self.assertEqual(result.stdout.strip(), str(sum(map(int, args))))
                    else:
                        self.assertNotEqual(result.returncode, 0)
                        self.assertEqual(result.stdout, "")

    def test_higher_order_and_zero_argument_extraction(self):
        module = """fun twiceCount (n : Nat) : Nat =
  (nat_rec (fn (i : Nat) => Nat -> Nat) (fn (x : Nat) => x)
    (fn (i : Nat) => fn (f : Nat -> Nat) => fn (x : Nat) => succ (f x)) n) n;
val answer : Sigma (n : Nat) * Id Nat n 6 = pair (twiceCount 3) (refl 6);
"""
        with tempfile.TemporaryDirectory() as work:
            source = Path(work, "numeric.odl")
            source.write_text(module)
            cli = [sys.executable, OBELISK_CLI]
            for entry, args, expected in (("answer", [], "6"), ("twiceCount", ["4"], "8")):
                interpreted = subprocess.check_output([*cli, "interpret", source, entry, *args], text=True)
                artifact = Path(work, "numeric.sml")
                subprocess.run([*cli, "extract", source, entry, "-o", artifact], check=True)
                with artifact.open("a") as stream:
                    stream.write("\nval _ = runObelisk (List.drop (CommandLine.arguments (), 2));\n")
                generated = subprocess.check_output(["poly", "--script", artifact, *args], text=True)
                self.assertEqual(interpreted.strip(), expected)
                self.assertEqual(generated, interpreted)

    def test_extraction_of_residual_data_recursors(self):
        module = """type T = Tree Nat;
type S = Sum Nat Nat;
type L = List Nat;
fun tree (n : Nat) : T = nat_rec (fn (i : Nat) => T) (leaf Nat 0)
  (fn (i : Nat) => fn (t : T) => branch Nat t (leaf Nat i)) n;
fun leaves (n : Nat) : L = tree_rec Nat (fn (t : T) => L)
  (fn (x : Nat) => cons Nat x (nil Nat))
  (fn (l : T) => fn (r : T) => fn (xs : L) => fn (ys : L) => cons Nat 9 xs) (tree n);
fun result (n : Nat) : Nat = sum_rec Nat Nat (fn (s : S) => Nat)
  (fn (x : Nat) => x) (fn (y : Nat) => succ y)
  (list_rec Nat (fn (xs : L) => S) (inl Nat Nat 0)
    (fn (x : Nat) => fn (tail : L) => fn (ih : S) => inr Nat Nat x) (leaves n));
"""
        with tempfile.TemporaryDirectory() as work:
            source = Path(work, "data.odl")
            source.write_text(module)
            code = subprocess.check_output([sys.executable, OBELISK_CLI, "extract", source, "result"], text=True)
            generated = Path(work, "data.sml")
            generated.write_text(code + '\nval _ = List.app (fn n => print (IntInf.toString (obeliskEntry n) ^ "\\n")) [0, 3];\n')
            actual = subprocess.check_output(["poly", "--script", generated], text=True)
            self.assertEqual(actual, "1\n10\n")
            for n, value in zip(("0", "3"), actual.splitlines()):
                interpreted = subprocess.check_output([sys.executable, OBELISK_CLI, "interpret", source, "result", n], text=True)
                self.assertEqual(interpreted.strip(), value)

    def test_extraction_rejects_proofs_and_checks_the_whole_module(self):
        with tempfile.TemporaryDirectory() as work:
            source = Path(work, "program.odl")
            output = Path(work, "executable")
            output.write_bytes(b"previous build")
            pair = "val p : Sigma (n : Nat) * Nat = pair 1 2;"
            for program, entry, commands in [
                ("val p : Id Nat 0 0 = refl 0;", "p", ("extract", "compile")),
                (pair, "p", ("extract",)),  # `compile` prints pairs, see the next test
                ("val n : Nat = 1; val bad : Id Nat 0 1 = refl 0;", "n", ("extract", "compile")),
                ("val n : Nat = 1;", "missing", ("extract", "compile")),
            ]:
                source.write_text(program)
                with self.subTest(program=program, entry=entry):
                    for command in commands:
                        failed = subprocess.run([sys.executable, OBELISK_CLI, command, source,
                                                 entry, "-o", output], capture_output=True)
                        self.assertNotEqual(failed.returncode, 0)
                        self.assertEqual(output.read_bytes(), b"previous build")
            original = source.read_bytes()
            failed = subprocess.run([sys.executable, OBELISK_CLI, "extract", source, "n", "-o", source],
                                    capture_output=True)
            self.assertNotEqual(failed.returncode, 0)
            self.assertEqual(source.read_bytes(), original)

    # [WHY] polyc links with a C compiler, which the worker container does not have (#8190).
    @unittest.skipUnless(shutil.which(os.environ.get("CXX") or "gcc"), "polyc needs a C compiler to link")
    def test_compiled_program_prints_a_pair(self):
        with tempfile.TemporaryDirectory() as work:
            source, output = Path(work, "program.odl"), Path(work, "executable")
            source.write_text("val p : Sigma (n : Nat) * Nat = pair 1 2;")
            subprocess.run([sys.executable, OBELISK_CLI, "compile", source, "p", "-o", output], check=True,
                           capture_output=True)
            self.assertEqual(subprocess.check_output([output]).strip(), b"(1, 2)")

    def test_inspection_and_numeric_argument_boundaries(self):
        source = Path(REPO_DIR, "examples/bootstrap/computational_witness.odl")
        cli = [sys.executable, OBELISK_CLI]
        inspected = subprocess.check_output([*cli, "inspect", source, "witness"])
        legacy = subprocess.check_output([Path(REPO_DIR, "tools/run_odl.sh"), "--inspect", source, "witness"])
        self.assertEqual(inspected, legacy)
        self.assertIn(b"witness : Nat", inspected)
        for arg in ("", "4 9", "--version", "12x"):
            with self.subTest(arg=arg):
                bad = subprocess.run([*cli, "interpret", source, "successorFunction", "--", arg],
                                     capture_output=True)
                self.assertNotEqual(bad.returncode, 0)
                self.assertFalse(bad.stdout)
        bad = subprocess.run([*cli, "inspect", source, "witness"], capture_output=True,
                             env=dict(os.environ, OBELISK_ODL_FUEL="20000junk"))
        self.assertNotEqual(bad.returncode, 0)
        self.assertFalse(bad.stdout)

    def test_cli_list_json(self):
        proc = subprocess.run(
            [sys.executable, OBELISK_CLI, "list", "--json"],
            capture_output=True,
            text=True,
            timeout=100,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = json.loads(proc.stdout)
        self.assertGreaterEqual(len(data["nbg_propositions_as_types"]), 30)
        self.assertGreaterEqual(len(data["stage3_quotation_schemas"]), 7)

    def test_cli_theorem_inspection_and_normalization(self):
        proc = subprocess.run(
            [sys.executable, OBELISK_CLI, "theorem", "proofEqSym", "--normalize", "--json"],
            capture_output=True,
            text=True,
            timeout=100,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(data["theorem"], "proofEqSym")
        self.assertTrue(data["subject_reduction"])
        self.assertEqual(data["checker"], "DependentTypeChecker")

    def test_universe_requires_both_class_closure_and_sethood(self):
        with tempfile.TemporaryDirectory() as work:
            source = Path(work, "universe.mktd3")
            source.write_text(r"""theory MKTD3;
theorem sethood : forall (U : Class). (U universe) -> (U set) =
  Lam (U : Class) => fn (h : Universe(U)) => snd(unfold(h, ((U class-universe) /\ (U set))));
theorem class_closure : forall (U : Class). (U universe) -> (U class-universe) =
  Lam (U : Class) => fn (h : Universe(U)) => fst(unfold(h, ((U class-universe) /\ (U set))));
theorem introduction : forall (U : Class). ((U class-universe) /\ (U set)) -> (U universe) =
  Lam (U : Class) => fn (h : ((U class-universe) /\ (U set))) => fold(h, (U universe));
""")
            command = [sys.executable, OBELISK_CLI, "compile", source, "--json"]
            good = subprocess.run(command, capture_output=True, text=True)
            self.assertEqual(good.returncode, 0, good.stderr)
            self.assertEqual(json.loads(good.stdout)["count"], 3)
            source.write_text("""theory MKTD3;
theorem missing_sethood : forall (U : Class). (U class-universe) -> (U universe) =
  Lam (U : Class) => fn (h : ClassUniverse(U)) => fold(h, (U universe));
""")
            bad = subprocess.run(command, capture_output=True, text=True)
            self.assertNotEqual(bad.returncode, 0)
            self.assertIn("conversion failed", bad.stderr + bad.stdout)

    def test_cli_compile_surface_nbg(self):
        proc = subprocess.run(
            [sys.executable, OBELISK_CLI, "compile", NBG_PROGRAMS, "--json"],
            capture_output=True,
            text=True,
            timeout=100,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(data["status"], "PASS")
        self.assertEqual(data["count"], 5)
        self.assertEqual(data["checker"], "DependentTypeChecker")

    def test_cli_quote_stage3_and_stratification_rejection(self):
        proc_ok = subprocess.run(
            [sys.executable, OBELISK_CLI, "quote", "separation_russell", "--ambient", "Fau"],
            capture_output=True,
            text=True,
            timeout=100,
        )
        self.assertEqual(proc_ok.returncode, 0, proc_ok.stderr)
        self.assertIn("[STAGE III VERIFIED]", proc_ok.stdout)

        proc_fail = subprocess.run(
            [sys.executable, OBELISK_CLI, "quote", "separation_russell", "--ambient", "Tau"],
            capture_output=True,
            text=True,
            timeout=100,
        )
        self.assertNotEqual(proc_fail.returncode, 0)
        self.assertIn("STRATIFICATION", proc_fail.stderr)

    def test_cli_rejects_frontend_only_proofs(self):
        # the front end knows that {a, b} is a set when a and b are; the kernel asks for a proof
        surface = """theory NBG_Predicative;

theorem pair_set_witness (a b : Class) (h : Set(a) /\\ Set(b)) : exists (x : Set). x = {a, b} =
  pack({a, b}, refl({a, b}), exists (x : Set). x = {a, b});
"""
        with tempfile.TemporaryDirectory() as work:
            source = Path(work, "pair_set_witness.mktd3")
            source.write_text(surface)
            cases = [
                (["theorem", "proofOrdinalTrichotomy", "--json"], "Unknown constant: pst_ordinal_trichotomy"),
                (["compile", str(source), "--json"], "no explicit proof that {a, b} is a set"),
            ]
            for args, reason in cases:
                with self.subTest(args=args):
                    proc = subprocess.run([sys.executable, OBELISK_CLI, *args], capture_output=True, text=True, timeout=100)
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn("MKTD3 kernel rejected", proc.stderr)
                    self.assertIn(reason, proc.stderr)
                    self.assertNotIn('"status": "PASS"', proc.stdout)

    def test_cli_foundation_proof_reaches_kernel(self):
        proc = subprocess.run(
            [sys.executable, OBELISK_CLI, "theorem", "proofNoSelfMembership", "--normalize", "--json"],
            capture_output=True, text=True, timeout=100,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(data["checker"], "DependentTypeChecker")
        self.assertTrue(data["subject_reduction"])

    def test_cli_actual_dependent_index_name(self):
        proc = subprocess.run(
            [sys.executable, OBELISK_CLI, "check", "thm_a01", "--normalize", "--json"],
            capture_output=True, text=True, timeout=100,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        record = json.loads(proc.stdout)
        self.assertEqual(record["theorem"], "thm_a01")
        self.assertEqual(record["proof_kind"], "Derived")
        self.assertIn("Prop", record["formula"])
        self.assertTrue(record["normalized_term"])
        self.assertTrue(record["subject_reduction"])
        axiom = subprocess.check_output([sys.executable, OBELISK_CLI, "check", "axm_global_choice", "--json"])
        self.assertEqual(json.loads(axiom)["proof_kind"], "Axiomatic")

    def test_verification_requires_exact_theorem_names(self):
        for command, query in (("check", "EqSym"), ("verify", "PROOFEQSYM")):
            result = subprocess.run([sys.executable, OBELISK_CLI, command, query, "--json"],
                                    text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse(result.stdout)
            self.assertIn("proofEqSym", result.stderr)

    def test_cli_quoted_unicode_paths_and_formula_aliases(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / 'proof "é\\.mktd3'
            source.write_text("theory NBG;\nformula Identity = Top -> Top;\n"
                              "theorem first : (Identity) = fn (h : Top) => h;\n"
                              "theorem second : (Identity) = first;\n", encoding="utf-8")
            proc = subprocess.run(
                [sys.executable, OBELISK_CLI, "compile", str(source), "--stage", "nbg",
                 "--json"],
                capture_output=True, text=True, timeout=100, cwd=tmp,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(json.loads(proc.stdout)["count"], 2)
            self.assertEqual(json.loads(proc.stdout)["theorems"][0]["declared_stage"], "NBG_Predicative")
            mismatch = subprocess.run([sys.executable, OBELISK_CLI, "verify", source, "--stage", "mk"],
                                      capture_output=True, text=True)
            self.assertNotEqual(mismatch.returncode, 0)
            self.assertIn("requested MK_Impredicative", mismatch.stderr)

    def test_cli_does_not_accept_early_successful_exit(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "early.ML"
            source.write_text("val _ = OS.Process.exit OS.Process.success;\n")
            proc = subprocess.run([sys.executable, OBELISK_CLI, "compile", str(source)],
                                  capture_output=True, text=True, timeout=100)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("before verification completed", proc.stderr)

    def test_cli_odl_checks_declarations_and_emits_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / 'identity "λ.odl'
            source.write_text("val identity : Nat -> Nat = fn (x : Nat) => x;\n")
            proc = subprocess.run([sys.executable, OBELISK_CLI, "compile", str(source), "--json"],
                                  capture_output=True, text=True, timeout=100)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(json.loads(proc.stdout)["declarations"][0]["name"], "identity")
            checked = subprocess.check_output([sys.executable, OBELISK_CLI, "check", str(source), "--json"])
            self.assertEqual(json.loads(checked), json.loads(proc.stdout))
            source.write_text("val wrong : Nat = fn (x : Nat) => x;\n")
            proc = subprocess.run([sys.executable, OBELISK_CLI, "compile", str(source), "--json"],
                                  capture_output=True, text=True, timeout=100)
            self.assertNotEqual(proc.returncode, 0)
            self.assertNotIn('"status": "PASS"', proc.stdout)

    def test_cli_status_and_version(self):
        proc_ver = subprocess.run(
            [sys.executable, OBELISK_CLI, "--version"],
            capture_output=True,
            text=True,
            timeout=100,
        )
        self.assertEqual(proc_ver.returncode, 0)
        self.assertIn("Obelisk Proof Assistant", proc_ver.stdout)

        proc_stat = subprocess.run(
            [sys.executable, OBELISK_CLI, "status", "--json"],
            capture_output=True,
            text=True,
            timeout=100,
        )
        self.assertEqual(proc_stat.returncode, 0)
        data = json.loads(proc_stat.stdout)
        self.assertIn("polyml", data)
        self.assertGreaterEqual(data["theorems_indexed"], 30)
        self.assertEqual(data["stage3_schemas"], 7)

    def test_cli_fuzzy_theorem_resolution(self):
        # Querying 'cantor' should resolve to 'proofCantorDiagonal'
        proc = subprocess.run(
            [sys.executable, OBELISK_CLI, "theorem", "cantor"],
            capture_output=True,
            text=True,
            timeout=100,
        )
        self.assertEqual(proc.returncode, 0)
        self.assertIn("proofCantorDiagonal", proc.stdout)

    def test_demo_uses_supported_kernel_checked_examples(self):
        proc = subprocess.run([sys.executable, OBELISK_CLI, "demo"],
                              capture_output=True, text=True, timeout=100)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("SELECTED THEOREM, SURFACE PROGRAM AND QUOTATION CHECKS PASSED", proc.stdout)

    def test_cli_welcome_and_verify_alias(self):
        proc_none = subprocess.run(
            [sys.executable, OBELISK_CLI],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=100,
        )
        self.assertEqual(proc_none.returncode, 0)
        self.assertIn("Core Commands:", proc_none.stdout)

        proc_ver = subprocess.run(
            [sys.executable, OBELISK_CLI, "verify", NBG_PROGRAMS, "--json"],
            capture_output=True,
            text=True,
            timeout=100,
        )
        self.assertEqual(proc_ver.returncode, 0)
        data = json.loads(proc_ver.stdout)
        self.assertEqual(data["status"], "PASS")


if __name__ == "__main__":
    unittest.main()
