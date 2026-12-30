#!/usr/bin/env python3
"""The type checker and the extractor of theory files, compiled by CakeML and applied to themselves (#8523).

  python3 program/experiments/cakeml/cakeml_bootstrap.py -o DIRECTORY

Stage 0 is the extractor in Poly/ML (obt_extract.ML). It writes the programs programs/check.obt and programs/compile.obt, and
CakeML compiles them. From then on Poly/ML takes no part: the compiled `check` checks the files of both programs, the
compiled `compile` writes both programs again, and the texts must be those of stage 0. CakeML would compile
equal texts to equal programs, so this is the fixpoint. DIRECTORY gets the executables check and compile and the texts check.cml and
compile.cml. What is still trusted: cakeml.dev.md."""
import argparse
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cakeml_program as cakeml  # noqa: E402
from tools import theory_files  # noqa: E402

NAMES = ("check", "compile")
MEMORY = {"CML_HEAP_SIZE": "3000", "CML_STACK_SIZE": "1000"}  # MiB


def whole(name):
    """The program with the files that it uses, as one text: a compiled program opens no file."""
    return theory_files.Files().whole(os.path.join(cakeml.REPO_DIR, "program", "obt", "programs", name + ".obt"))


def output(program, text):
    done = subprocess.run([program], input=text, capture_output=True, text=True, env={**MEMORY, **os.environ})
    if done.returncode or done.stderr:
        raise RuntimeError(f"{program}, exit code {done.returncode}: {done.stderr[:1000]}")
    return done.stdout


def verdicts(report):
    """The number of lines NAME|PART|KIND|PROBLEM and those with a problem; every line that is none of these counts as a problem."""
    lines = report.splitlines()
    return len(lines), [line for line in lines if line.count("|") < 3 or not line.endswith("|-")]


def bootstrap(directory):
    """Builds both programs in the directory; the steps done, one line each. RuntimeError if one fails."""
    os.makedirs(directory, exist_ok=True)
    programs = {name: os.path.join(directory, name) for name in NAMES}

    def stage_0(name):
        text = cakeml.extracted(os.path.join(cakeml.REPO_DIR, "program", "obt", "programs", name + ".obt"), whole=True)
        with open(programs[name] + ".cml", "w", encoding="utf-8") as f:
            f.write(cakeml.with_runtime(text))
        cakeml.compile_cakeml(cakeml.with_runtime(text), programs[name])
        return text

    # [WHY] Two at a time: one run of a program needs up to 4 GB.
    with ThreadPoolExecutor(2) as pool:
        texts = dict(zip(NAMES, pool.map(stage_0, NAMES)))
        yield "stage 0: Poly/ML wrote both programs, CakeML compiled them"
        for name, report in zip(NAMES, pool.map(lambda n: output(programs["check"], whole(n)), NAMES)):
            count, problems = verdicts(report)
            if problems or not count:
                raise RuntimeError(f"check rejects {name}.obt: {problems[:5]}")
            yield f"check accepts the file of {name}, itself included: {count} rules and blocks"
        for name, again in zip(NAMES, pool.map(lambda n: output(programs["compile"], whole(n)), NAMES)):
            if again != texts[name]:
                raise RuntimeError(f"compile writes another program {name} than stage 0")
            yield f"compile writes the program {name} as stage 0 wrote it: {len(again)} characters"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("-o", dest="directory", required=True)
    try:
        for step in bootstrap(os.path.abspath(parser.parse_args().directory)):
            print(step, flush=True)
    except RuntimeError as error:
        sys.exit(f"cakeml_bootstrap: {error}")
