#!/usr/bin/env python3
"""Check all theorems of BASE in Rocq (Coq), an independent proof checker. Takes about two minutes.

    python3 tools/check_base_in_rocq.py [DIR]      DIR keeps the .v files

What is checked and what a reader has to compare: program/base/base_rocq.ML.dev.md."""
from concurrent.futures import ThreadPoolExecutor
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# [WHY] base_recorder.ML comes after the files that it wraps and before the first theorem.
FILES = ["shared/libs/000_use_all_libs.ML", "shared/libs/display_name.ML", "shared/libs/marked_names.ML",
         "base/base_pedestal.ML", "base/base_deduction.ML", "base/base_print.ML", "base/base_trees.ML",
         "base/class_prover.ML", "base/base_recorder.ML", "base/base_theorems.ML", "base/base_prover.ML",
         "base/base_library.ML", "base/base_syntax.ML", "base/base_reader.ML", "base/base_pairs.ML", "base/base_inference.ML", "base/base_files.ML",
         "base/base_rocq.ML", "base/base_rocq_files.ML"]
FIRST = ["base_axioms", "base_rules", "base_proofs"]        # each needs those before it
OTHERS = ["base_library_proofs", "base_inference_proofs"]   # both need FIRST only


def run_with_proofs(code, files=()):
    """Run SML code after BASE with all its recorded proofs, and after the files."""
    code = "".join('val _ = PolyML.use "%s";\n' % f for f in [*FILES, *files]) + code
    r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "3000"], input=code,
                       cwd=os.path.join(ROOT, "program"), capture_output=True, text=True, timeout=400)
    if r.returncode != 0:
        raise RuntimeError((r.stdout + r.stderr)[-2000:])


def export(folder):
    """Write base_rules.v and the files of base_rocq_files.ML."""
    run_with_proofs('val _ = BaseRocq.write "%s" (BaseRocqFiles.all ());\n' % os.path.abspath(folder))
    shutil.copy(os.path.join(ROOT, "program", "base", "base_rules.v"), folder)


def rocq(folder, name):
    """(accepted, output of coqc)"""
    r = subprocess.run(["coqc", "-q", "-noglob", name + ".v"], cwd=folder, capture_output=True, text=True, timeout=400)
    return r.returncode == 0, r.stdout + r.stderr


def assumed(output):
    """The names that Print Assumptions lists. [WHY] The colon after a long name stands on the next line."""
    return set(re.findall(r"^([A-Za-z_][\w']*)\s*:", output, re.M)) - {"Axioms"}


def check_file(folder, name):
    """(accepted, output): Rocq accepts the file, and no theorem in it rests on more than base_axioms.v."""
    accepted, output = rocq(folder, name)
    if not accepted:
        return False, output
    with open(os.path.join(folder, "base_axioms.v")) as f:
        declared = {n for line in re.findall(r"^(?:Parameter|Axiom) ([^:]+) :", f.read(), re.M) for n in line.split()}
    extra = assumed(output) - declared
    return not extra, "not declared in base_axioms.v: %s" % sorted(extra) if extra else output


def check(folder):
    """(accepted, output) of all files"""
    for name in FIRST:
        accepted, output = check_file(folder, name)
        if not accepted:
            return False, output
    with ThreadPoolExecutor(len(OTHERS)) as pool:
        results = list(pool.map(lambda name: check_file(folder, name), OTHERS))
    return all(ok for ok, _ in results), "\n".join(output for ok, output in results if not ok)


def theorems(folder):
    """The named theorems; step_<n> are the lemmas between them."""
    names = []
    for name in FIRST[2:] + OTHERS:
        with open(os.path.join(folder, name + ".v")) as f:
            names += re.findall(r"^Theorem (?!step_\d+ )(\w+)", f.read(), re.M)
    return names


def main():
    folder = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp(prefix="base_rocq_")
    os.makedirs(folder, exist_ok=True)
    try:
        export(folder)
        accepted, output = check(folder)
        names = theorems(folder)
        print("accepted by Rocq, %d theorems: %s" % (len(names), ", ".join(names)) if accepted
              else output[-2000:] + "\nREJECTED")
        return 0 if accepted else 1
    finally:
        if len(sys.argv) < 2:
            shutil.rmtree(folder)


if __name__ == "__main__":
    sys.exit(main())
