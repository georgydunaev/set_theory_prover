#!/usr/bin/env python3
"""Check the theorems of program/base/base_theorems.ML in Rocq (Coq), an independent proof checker.

    python3 tools/check_base_in_rocq.py [DIR]      DIR keeps the three .v files

What is checked and what a reader has to compare: program/base/base_rocq.ML.dev.md."""
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILES = ["shared/libs/000_use_all_libs.ML", "base/base_pedestal.ML", "base/base_deduction.ML",
         "base/base_recorder.ML", "base/base_theorems.ML", "base/base_rocq.ML"]


def export(folder):
    """Write base_axioms.v, base_rules.v and base_proofs.v."""
    code = "".join('val _ = PolyML.use "%s";\n' % f for f in FILES) + (
        'val _ = BaseRocq.write "%s" (("comprehension", BaseTheorems.comprehension) :: BaseTheorems.theorems);\n'
        % os.path.abspath(folder))
    r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "1500"], input=code,
                       cwd=os.path.join(ROOT, "program"), capture_output=True, text=True, timeout=100)
    if r.returncode != 0:
        raise RuntimeError((r.stdout + r.stderr)[-2000:])
    shutil.copy(os.path.join(ROOT, "program", "base", "base_rules.v"), folder)


def rocq(folder, name):
    """(accepted, output of coqc)"""
    r = subprocess.run(["coqc", "-q", name + ".v"], cwd=folder, capture_output=True, text=True, timeout=100)
    return r.returncode == 0, r.stdout + r.stderr


def check(folder):
    """(accepted, output): all three files, and no theorem rests on more than base_axioms.v."""
    output = ""
    for name in ["base_axioms", "base_rules", "base_proofs"]:
        accepted, output = rocq(folder, name)
        if not accepted:
            return False, output
    with open(os.path.join(folder, "base_axioms.v")) as f:
        declared = {n for line in re.findall(r"^(?:Parameter|Axiom) ([^:]+) :", f.read(), re.M) for n in line.split()}
    extra = set(re.findall(r"^([A-Za-z_]\w*) :", output, re.M)) - declared
    return not extra, "not declared in base_axioms.v: %s" % sorted(extra) if extra else output


def main():
    folder = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp(prefix="base_rocq_")
    os.makedirs(folder, exist_ok=True)
    try:
        export(folder)
        accepted, output = check(folder)
        with open(os.path.join(folder, "base_proofs.v")) as f:
            names = re.findall(r"^Theorem (\w+)", f.read(), re.M)
        print("accepted by Rocq: " + ", ".join(names) if accepted else output[-2000:] + "\nREJECTED")
        return 0 if accepted else 1
    finally:
        if len(sys.argv) < 2:
            shutil.rmtree(folder)


if __name__ == "__main__":
    sys.exit(main())
