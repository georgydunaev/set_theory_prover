#!/usr/bin/env python3
"""Check a finite K/S/MP proof with the proof checker written in ODL.

JSON input: {"version": 1, "goal": formula, "proof": proof}.
Formulas: ["atom", n] or ["imp", a, b].
Proofs: ["K", a, b], ["S", a, b, c], or ["MP", minor, major].
Python validates and translates syntax only; inference is performed by ODL.
A successful run emits [1], or a universal validity proof with --certificate.
Resource exhaustion is failure, never acceptance.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MAX_BYTES = 1_048_576
MAX_NODES = 1024
MAX_DEPTH = 64
MAX_ATOM = 1024


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def decode(document):
    if (type(document) is not dict or set(document) != {"version", "goal", "proof"}
            or type(document["version"]) is not int or document["version"] != 1):
        raise ValueError("Expected exactly version (integer 1), goal and proof")
    remaining = MAX_NODES

    def node(value, depth):
        nonlocal remaining
        remaining -= 1
        if remaining < 0 or depth > MAX_DEPTH:
            raise ValueError("Proof exceeds the node or depth limit")
        if type(value) is not list or not value or type(value[0]) is not str:
            raise ValueError("Syntax nodes must be tagged JSON arrays")
        return value[0]

    def formula(value, depth):
        tag = node(value, depth)
        if tag == "atom" and len(value) == 2:
            n = value[1]
            if type(n) is not int or not 0 <= n <= MAX_ATOM:
                raise ValueError(f"Atom index must be an integer from 0 to {MAX_ATOM}")
            return f"(atom {n})"
        if tag == "imp" and len(value) == 3:
            return f"(implies {formula(value[1], depth + 1)} {formula(value[2], depth + 1)})"
        raise ValueError("Unknown formula constructor or wrong arity")

    def proof(value, depth):
        tag = node(value, depth)
        if tag == "K" and len(value) == 3:
            return f"(pK {formula(value[1], depth + 1)} {formula(value[2], depth + 1)})"
        if tag == "S" and len(value) == 4:
            args = " ".join(formula(x, depth + 1) for x in value[1:])
            return f"(pS {args})"
        if tag == "MP" and len(value) == 3:
            return f"(pMP {proof(value[1], depth + 1)} {proof(value[2], depth + 1)})"
        raise ValueError("Unknown proof constructor or wrong arity")

    goal = formula(document["goal"], 0)
    term = proof(document["proof"], 0)
    return goal, term


def run(path, certificate=False):
    with path.open("rb") as source:
        data = source.read(MAX_BYTES + 1)
    if len(data) > MAX_BYTES:
        raise ValueError("Proof JSON exceeds the byte limit")
    document = json.loads(data, object_pairs_hook=unique_object)
    goal, proof = decode(document)
    library = ROOT / "examples/bootstrap"
    module = "\n".join((library / name).read_text() for name in (
        "typed_propositional_checker.odl", "certified_equality.odl",
        "certified_propositional_checker.odl"))
    module += f"\nval submittedGoal : Formula = {goal};\n"
    module += f"val submittedProof : Proof = {proof};\n"
    module += "val submittedCertificate : Sum Nat (Valid submittedGoal) = certifiedCheck submittedProof submittedGoal;\n"
    module += "val submittedCheck : Nat = certificateStatus (Valid submittedGoal) submittedCertificate;\n"
    # This assertion is checked by MKTD3; the caller cannot supply a success bit.
    module += "val submittedAccepted : Id Nat submittedCheck 1 = refl 1;\n"
    module += "val submittedReceipt : List Nat = cons Nat submittedCheck (nil Nat);\n"
    with tempfile.TemporaryDirectory(prefix="odl-proof-") as temporary:
        source = Path(temporary) / "proof.odl"
        source.write_text(module)
        env = os.environ.copy()
        env.setdefault("OBELISK_ODL_FUEL", "2000000")
        result = subprocess.run(["bash", str(ROOT / "tools/run_odl.sh"),
                                 "--inspect" if certificate else "--emit-nats",
                                 str(source), "submittedCertificate" if certificate else "submittedReceipt"], env=env, timeout=60, check=False)
    return result.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path)
    parser.add_argument("--certificate", action="store_true", help="display the computed universal validity proof")
    args = parser.parse_args()
    try:
        return run(args.proof, args.certificate)
    except (OSError, ValueError, RecursionError, subprocess.TimeoutExpired) as error:
        print(f"Proof: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
