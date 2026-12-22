"""Run Standard ML code in Poly/ML and see whether it ran to its end."""
import os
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


def build_nbg_load_preamble() -> str:
    modules = [
        "shared/libs/unicodedefs.ML",
        "shared/libs/system_names.ML",
        "mktd3/kernel/dependent_syntax.ML",
        "mktd3/kernel/dependent_substitution.ML",
        "mktd3/kernel/dependent_reduction.ML",
        "mktd3/kernel/dependent_definitions.ML",
        "mktd3/kernel/dependent_eval.ML",
        "mktd3/kernel/dependent_typechecker.ML",
        "mktd3/library/verified_theorems.ML",
        "mktd2/mktd2_classification.ML",
        "mktd3/nbg/nbg_compiler.ML",
        "mktd3/nbg/nbg_tactics.ML",
        "mktd3/nbg/nbg_set_algebra.ML",
        "mktd3/nbg/nbg_quat_stage3.ML",
        "mktd3/nbg/nbg_surface_compiler.ML",
        "mktd3/nbg/nbg_functions.ML",
        "mktd3/nbg/nbg_relational_algebra.ML",
        "mktd3/nbg/nbg_function_spaces.ML",
        "mktd3/nbg/nbg_power_theorems.ML",
        "mktd3/nbg/nbg_quotients.ML",
        "mktd3/nbg/nbg_orders.ML",
        "mktd3/nbg/nbg_regularity.ML",
        "mktd3/nbg/nbg_choice_theorems.ML",
        "mktd3/nbg/nbg_limitation_of_size.ML",
        "mktd3/nbg/nbg_ordinal_properties.ML",
        "mktd3/nbg/nbg_ordinals.ML",
        "mktd3/nbg/nbg_quat_ext.ML",
        "mktd3/nbg/nbg_kernel_bridge.ML",
    ]
    lines = []
    for m in modules:
        full_path = os.path.join(PROGRAM_DIR, m)
        lines.append(f"PolyML.use {sml_string(full_path)};")
    return "\n".join(lines)
