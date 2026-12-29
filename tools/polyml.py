"""Run Standard ML code in Poly/ML and see whether it ran to its end."""
import os
import re
import secrets
import subprocess
from typing import Tuple

from tools.run_ml_safe import get_poly_bin
from tools.sml_utils import sml_string

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")


def find_poly_binary() -> str:
    binary = get_poly_bin()
    if binary:
        return binary
    raise RuntimeError("Poly/ML binary ('poly') not found on PATH or /botworkspace/installed/poly")


def poly_version() -> str:
    """What `poly -v` prints; empty if there is no Poly/ML."""
    try:
        return subprocess.run([find_poly_binary(), "-v"], capture_output=True, text=True).stdout.strip()
    except (OSError, RuntimeError):
        return ""


def run_polyml(sml_code: str, timeout: int = 100, heap: int = 1500) -> Tuple[int, str, str]:
    marker = "OBELISK_RUN_COMPLETE_" + secrets.token_hex(16)
    full_script = sml_code + f'\nval _ = print "\\n{marker}\\n";\nval _ = OS.Process.exit OS.Process.success;\n'
    try:
        poly_bin = find_poly_binary()
        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit", "--maxheap", str(heap)],
            input=full_script,
            text=True,
            capture_output=True,
            timeout=timeout,
            cwd=REPO_DIR,
        )
    except subprocess.TimeoutExpired:
        return 124, "", f"Poly/ML exceeded the {timeout}-second time limit."
    except (OSError, RuntimeError) as exc:
        return 1, "", str(exc)
    # [WHY] A loaded file can exit successfully before the requested checks run.
    # Exit status alone is not evidence that verification reached its end.
    if proc.returncode == 0 and marker not in proc.stdout.splitlines():
        return 1, proc.stdout, "Poly/ML exited before verification completed."
    out = "\n".join(line for line in proc.stdout.splitlines() if line != marker)
    return proc.returncode, out, proc.stderr


# Everything that proof expressions and the libraries written with them need, in load order.
PROOF_EXPRESSION_MODULES = [
    "shared/libs/unicodedefs.ML",
    "shared/libs/system_names.ML",
    "mktd3/pedestal/dependent_syntax.ML",
    "mktd3/pedestal/dependent_substitution.ML",
    "mktd3/pedestal/dependent_reduction.ML",
    "mktd3/pedestal/dependent_definitions.ML",
    "mktd3/pedestal/dependent_eval.ML",
    "mktd3/pedestal/dependent_typechecker.ML",
    "mktd3/library/verified_theorems.ML",
    "mktd2/mktd2_classification.ML",
    "mktd3/surface/proof_expressions.ML",
    "mktd3/surface/proof_expression_tactics.ML",
    "mktd3/library/nbg_set_algebra.ML",
    "mktd3/library/nbg_quat_stage3.ML",
    "mktd3/surface/proof_expression_reader.ML",
    "mktd3/library/nbg_functions.ML",
    "mktd3/library/nbg_relational_algebra.ML",
    "mktd3/library/nbg_function_spaces.ML",
    "mktd3/library/nbg_power_theorems.ML",
    "mktd3/library/nbg_quotients.ML",
    "mktd3/library/nbg_orders.ML",
    "mktd3/library/nbg_regularity.ML",
    "mktd3/library/nbg_choice_theorems.ML",
    "mktd3/library/nbg_limitation_of_size.ML",
    "mktd3/library/nbg_ordinal_properties.ML",
    "mktd3/library/nbg_ordinals.ML",
    "mktd3/library/nbg_quat_ext.ML",
    "mktd3/surface/proof_expression_to_pedestal.ML",
]


def build_nbg_load_preamble() -> str:
    lines = []
    for m in PROOF_EXPRESSION_MODULES:
        full_path = os.path.join(PROGRAM_DIR, m)
        lines.append(f"PolyML.use {sml_string(full_path)};")
    return "\n".join(lines)


def proof_expression_proofs():
    """(file, structure, value) of every proof that PROOF_EXPRESSION_MODULES state as `val proofNAME : Expr =`;
    a value that a later module opens is listed once, where it is stated."""
    seen = set()
    for module in PROOF_EXPRESSION_MODULES:
        with open(os.path.join(PROGRAM_DIR, module), encoding="utf-8") as f:
            text = f.read()
        for value in re.findall(r"^  val (proof\w+)\s*:\s*(?:ProofExpressions\.)?Expr\b", text, re.M):
            if value not in seen:
                seen.add(value)
                yield os.path.basename(module), re.search(r"^structure (\w+)", text, re.M).group(1), value
