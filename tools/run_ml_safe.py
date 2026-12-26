#!/usr/bin/env python3
"""
tools/run_ml_safe.py — Safe Standard ML / PolyML Execution & Compilation Verifier.

Runs Poly/ML or SML# non-interactively with a per-process timeout. Reports
unavailable compilers and incomplete Poly/ML loads as failures. Can check an
individual source file or the repository's master loader.
"""

import os
import secrets
import sys
import time
import shutil
import argparse
import subprocess

if __package__:
    from .sml_utils import sml_string
else:
    from sml_utils import sml_string

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
POLY_SETUP_TIMEOUT_SEC = 15

def _ensure_local_poly() -> str | None:
    wrapper = "/botworkspace/installed/poly"
    root_dir = "/botworkspace/installed/polyml-root"
    deb_dir = "/botworkspace/installed/polyml-debs"
    if os.path.isfile(wrapper) and os.access(wrapper, os.X_OK):
        return wrapper
    if os.path.isdir(deb_dir):
        # [WHY] All archives share one setup budget; compilation has its own
        # timeout. Discovery must not start an unbounded package extraction.
        deadline = time.monotonic() + POLY_SETUP_TIMEOUT_SEC
        try:
            os.makedirs(root_dir, exist_ok=True)
            for fname in sorted(os.listdir(deb_dir)):
                if fname.endswith(".deb"):
                    remaining = deadline - time.monotonic()
                    if remaining <= 0:
                        raise TimeoutError("Poly/ML setup budget exhausted")
                    subprocess.run(["dpkg-deb", "-x", os.path.join(deb_dir, fname), root_dir],
                                   check=True, timeout=remaining, stdin=subprocess.DEVNULL)
            if not (os.path.isfile(root_dir + "/usr/bin/poly") and
                    os.access(root_dir + "/usr/bin/poly", os.X_OK)):
                raise RuntimeError("Extracted Poly/ML executable is missing")
            script = (
                "#!/bin/sh\n"
                f'export LD_LIBRARY_PATH="{root_dir}/usr/lib/x86_64-linux-gnu${{LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}}"\n'
                f'exec "{root_dir}/usr/bin/poly" "$@"\n'
            )
            tmp = wrapper + ".staged"
            with open(tmp, "w", encoding="utf-8") as f:
                f.write(script)
            os.chmod(tmp, 0o755)
            os.replace(tmp, wrapper)
            return wrapper
        except (OSError, subprocess.SubprocessError, RuntimeError) as error:
            raise RuntimeError(f"Poly/ML setup failed: {error}") from error
    return None

def get_poly_bin():
    # [WHY] Respect the toolchain selected by PATH, as the shell verification
    # scripts do; an old workspace installation must not shadow an upgrade.
    for candidate in (shutil.which("poly"), "/botworkspace/installed/poly", "/usr/local/bin/poly", "/usr/bin/poly"):
        if candidate and os.path.isfile(candidate) and os.access(candidate, os.X_OK):
            return candidate
    return _ensure_local_poly()

def get_smlsharp_bin():
    return shutil.which("smlsharp")

def run_ml_safe(ml_file: str, timeout_sec: int = 15, verbose: bool = False):
    """
    Run with a compiler-process timeout and a separate 15-second extraction budget.

    Discovery/filesystem operations are not covered by the compiler timeout.
    Arbitrary child processes spawned by source code are not sandboxed or managed.
    """
    abs_path = os.path.abspath(ml_file)
    if not os.path.isfile(abs_path):
        return {
            "status": "ERROR",
            "file": ml_file,
            "message": f"File not found: {ml_file}",
            "time_ms": 0
        }
    if timeout_sec <= 0:
        return {"status": "ERROR", "file": abs_path,
                "message": "Timeout must be positive.", "time_ms": 0}

    start_time = time.monotonic()
    try:
        poly_bin = get_poly_bin()
        smlsharp_bin = get_smlsharp_bin()
    except RuntimeError as error:
        return {"status": "ERROR", "engine": None, "file": os.path.basename(abs_path),
                "message": str(error),
                "time_ms": int((time.monotonic() - start_time) * 1000)}
    marker = "OBELISK_ML_COMPLETE_" + secrets.token_hex(16)

    # Priority 1: PolyML (native Obelisk development engine)
    if poly_bin:
        # Wrap evaluation with OS.Process.exit to guarantee no interactive prompt is entered
        eval_expr = (f'PolyML.use {sml_string(abs_path)}; '
                     f'print "\\n{marker}\\n"; OS.Process.exit OS.Process.success;')
        cmd = [poly_bin, "-q", "--error-exit", "--maxheap", "1500", "--eval", eval_expr]
        engine = "PolyML"
    elif smlsharp_bin:
        # SML# native compiler
        cmd = [smlsharp_bin, "-c", abs_path, "-o", "/dev/null"]
        engine = "SML#"
    else:
        # [WHY] Reading source text is not compilation. In particular, arbitrary
        # malformed SML must never receive PASS when no compiler is available.
        return {
            "status": "UNAVAILABLE", "engine": None,
            "file": os.path.basename(abs_path),
            "message": "No Poly/ML or SML# compiler is available; source was not checked.",
            "time_ms": int((time.monotonic() - start_time) * 1000),
        }

    if cmd:
        try:
            # stdin=DEVNULL guarantees the CLI will NEVER hang waiting for terminal input
            proc = subprocess.run(
                cmd,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                timeout=timeout_sec,
                cwd=PROGRAM_DIR
            )
            elapsed_ms = int((time.monotonic() - start_time) * 1000)
            completed = engine != "PolyML" or marker in proc.stdout.splitlines()
            if proc.returncode == 0 and completed:
                return {
                    "status": "PASS",
                    "engine": engine,
                    "file": os.path.basename(abs_path),
                    "message": "Compiled successfully without errors.",
                    "time_ms": elapsed_ms,
                    "output": "\n".join(line for line in proc.stdout.splitlines() if line != marker)
                }
            else:
                err = (proc.stderr or proc.stdout).strip()
                if proc.returncode == 0 and not completed:
                    err = "Poly/ML exited before compilation completed."
                return {
                    "status": "FAIL",
                    "engine": engine,
                    "file": os.path.basename(abs_path),
                    "message": err or f"Process exited with non-zero code {proc.returncode}",
                    "time_ms": elapsed_ms
                }
        except subprocess.TimeoutExpired:
            return {
                "status": "TIMEOUT",
                "engine": engine,
                "file": os.path.basename(abs_path),
                "message": f"Compiler process exceeded its {timeout_sec}s timeout and was stopped.",
                "time_ms": int((time.monotonic() - start_time) * 1000)
            }
        except Exception as e:
            return {
                "status": "ERROR",
                "engine": engine,
                "file": os.path.basename(abs_path),
                "message": str(e),
                "time_ms": int((time.monotonic() - start_time) * 1000)
            }

def check_all_modules(timeout_sec: int = 15):
    """
    Regularly checks that all Standard ML modules in program/ compile cleanly.
    """
    print("=" * 70)
    print("     OBELISK SAFE ML COMPILATION & EXECUTION RUNNER")
    print(f"     Time: {time.strftime('%Y-%m-%d %H:%M:%SZ', time.gmtime())}")
    print(f"     Timeout limit: {timeout_sec}s (per compiler process)")
    print("=" * 70)

    # Master loader for the selected foundational Obelisk modules
    master_file = os.path.join(PROGRAM_DIR, "all_obelisk_modules.ML")
    if not os.path.isfile(master_file):
        print(f"[ERROR] Master loader not found: {master_file}")
        return False
    else:
        print("  --> Running Master Topological Loader...")
        master_res = run_ml_safe(master_file, timeout_sec=timeout_sec)
        status_tag = f"[{master_res['status']}]"
        print(f"  {status_tag:10s} {master_res['file']:30s} ({master_res.get('engine', 'ML')} · {master_res['time_ms']}ms)")
        if master_res["status"] != "PASS":
            print(f"  ERROR: {master_res['message']}")
            print("=" * 70)
            return False
        print("      [+] Master loader completed successfully.")

    print("=" * 70)
    print("Summary: Master loader checked successfully.")
    print("=" * 70)
    return True

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Safely run or compile ML code without hanging CLI.")
    parser.add_argument("file", nargs="?", help="Specific .ML file to run or check")
    parser.add_argument("--check-all", action="store_true", help="Batch-check all key ML modules in program/")
    parser.add_argument("--timeout", type=int, default=15,
                        help="Compiler-process timeout in seconds (default: 15); legacy extraction has a separate 15s budget")

    args = parser.parse_args()

    if args.check_all or not args.file:
        success = check_all_modules(timeout_sec=args.timeout)
        sys.exit(0 if success else 1)
    else:
        res = run_ml_safe(args.file, timeout_sec=args.timeout)
        print(f"[{res['status']}] {res['file']} ({res.get('engine', 'ML')} · {res['time_ms']}ms)")
        print(res["message"])
        sys.exit(0 if res["status"] in ("PASS", "SKIP") else 1)
