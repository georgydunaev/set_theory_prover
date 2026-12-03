#!/usr/bin/env python3
"""Run a JSON list of opcodes with the VM implemented in ODL.

This is untrusted input plumbing. The ODL module and success assertion are
checked before a stack is emitted; the Python code implements no VM opcodes.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MAX_BYTES = 1_048_576
MAX_INSTRUCTIONS = 1024
MAX_OPCODE = 1024
TIMEOUT_SECONDS = 60


def decode(instructions):
    if type(instructions) is not list or any(type(n) is not int or n < 0 for n in instructions):
        raise ValueError("Bytecode must be a JSON list of nonnegative integer opcodes")
    if len(instructions) > MAX_INSTRUCTIONS:
        raise ValueError("Bytecode exceeds the instruction limit")
    if any(n > MAX_OPCODE for n in instructions):
        raise ValueError("Bytecode exceeds the opcode magnitude limit")
    # Unknown opcodes within the structural bounds still reach the ODL VM.
    return "".join(f"(cons Nat {n} " for n in instructions) + "(nil Nat)" + ")" * len(instructions)


def run(path):
    with path.open("rb") as source:
        data = source.read(MAX_BYTES + 1)
    if len(data) > MAX_BYTES:
        raise ValueError("Bytecode JSON exceeds the byte limit")
    code = decode(json.loads(data))
    module = (ROOT / "examples/bootstrap/instruction_compiler.odl").read_text()
    module += f"\nval decodedCode : Code = {code};\n"
    module += "val decodedState : State = runCode decodedCode;\n"
    # The source checker computes the ODL VM's status. An invalid opcode or
    # underflow makes this equality fail; the caller cannot supply a success bit.
    module += "val decodedSuccess : Id Nat (fst decodedState) 1 = refl 1;\n"
    module += "val decodedStack : Stack = snd decodedState;\n"
    with tempfile.TemporaryDirectory(prefix="odl-bytecode-") as temporary:
        source = Path(temporary) / "program.odl"
        source.write_text(module)
        result = subprocess.run(["bash", str(ROOT / "tools/run_odl.sh"), "--emit-nats",
                                 str(source), "decodedStack"], check=False, timeout=TIMEOUT_SECONDS)
    return result.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bytecode", type=Path)
    args = parser.parse_args()
    try:
        return run(args.bytecode)
    except (OSError, ValueError, RecursionError, subprocess.TimeoutExpired) as error:
        print(f"Bytecode: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
