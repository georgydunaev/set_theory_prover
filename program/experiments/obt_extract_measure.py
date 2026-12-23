#!/usr/bin/env python3
"""Measure the programs that the extractors write from one theory file (#8455).

  python3 program/experiments/obt_extract_measure.py build FILE.obt FOLDER [VARIANT...]
  python3 program/experiments/obt_extract_measure.py run FOLDER INPUT [--rounds N] [--other CORES] [--gc-threads N] [VARIANT...]

build writes the program of each variant to FOLDER. run gives each the text INPUT, one variant after the other, N rounds,
so that a slow time of the machine meets all of them; the output must be the same bytes. It prints the lowest, the median
and the highest wall time, the processor time and the largest memory, and each run on the standard error output as it ends.
A run begins when the other processes of the machine use less than CORES processors, and is repeated if they used more on
average during it (from /proc/stat, less what the program used itself). [WHY] One other program slows these down although
processors are free: they share the memory.
--gc-threads 1: the garbage collector runs on one processor, so that wall time and processor time are nearly the same;
without it, Poly/ML takes all processors.
Take testing/poly.lock for build; run takes it for each run of a program, so that others can work in between.
A VARIANT of run is any program in FOLDER, in this order; those that build writes are VALUES-RULES-SELECTORS:"""
import argparse
import fcntl
import os
import statistics
import subprocess
import sys
import tempfile
import time

REPO_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, REPO_DIR)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import obt_extract_typed  # noqa: E402

VARIANTS = {f"{values}-{rules}-{selectors}": {"types": values == "typed", "tree": rules == "tree", "inline": selectors == "inplace"}
            for values in ("universal", "typed") for rules in ("onebyone", "tree") for selectors in ("called", "inplace")}
LOCK = "/botworkspace/testing/poly.lock"
TICKS = os.sysconf("SC_CLK_TCK")


def busy():
    """The processor time that all processes of the machine have used, in seconds."""
    with open("/proc/stat", encoding="ascii") as f:
        user, nice, system, _idle, _wait, irq, softirq = map(int, f.readline().split()[1:8])
    return (user + nice + system + irq + softirq) / TICKS


def run(command, text):
    """(wall time, processor time, memory in MB, processors that others used, output)"""
    with tempfile.TemporaryFile() as given, tempfile.TemporaryFile() as out:
        given.write(text)
        given.seek(0)
        before, start = busy(), time.monotonic()
        process = subprocess.Popen(command, stdin=given, stdout=out)
        _, status, used = os.wait4(process.pid, 0)
        wall, after = time.monotonic() - start, busy()
        process.returncode = os.waitstatus_to_exitcode(status)
        out.seek(0)
        output = out.read()
    if process.returncode:
        sys.exit(f"{command[0]}: exit code {process.returncode}")
    processor = used.ru_utime + used.ru_stime
    return wall, processor, used.ru_maxrss / 1024, max(0.0, after - before - processor) / wall, output


def quiet_run(command, text, other, attempts=600):
    """The figures of a run that nothing disturbed, the output, and how many runs were disturbed before it."""
    disturbed = 0
    with open(LOCK, "a", encoding="ascii") as lock:
        for _ in range(attempts):
            fcntl.flock(lock, fcntl.LOCK_EX)
            before = busy()
            time.sleep(1)
            if busy() - before <= other:
                *figures, load, output = run(command, text)
                if load <= other:
                    return figures, output, disturbed
                disturbed += 1
            fcntl.flock(lock, fcntl.LOCK_UN)
            time.sleep(1)
    sys.exit("the machine is never quiet")


def measure(folder, variants, text, rounds, other, options):
    results, expected, repeated = {v: [] for v in variants}, None, 0
    for _ in range(rounds):
        for variant in variants:
            figures, output, disturbed = quiet_run([os.path.join(folder, variant), *options], text, other)
            if expected not in (None, output):
                sys.exit(f"{variant} gives another output")
            expected, repeated = output, repeated + disturbed
            results[variant].append(figures)
            print(f"  {variant}: {figures[0]:.2f} s", file=sys.stderr, flush=True)
    print(f"{len(text)} bytes of input, {len(expected)} bytes of output, {repeated} disturbed runs left out")
    print("| variant | runs | wall time: lowest, median, highest (s) | processor time, median (s) | memory, highest (MB) |\n|---|---|---|---|---|")
    for variant, rows in results.items():
        wall, processor, memory = zip(*rows)
        print(f"| {variant} | {len(rows)} | {min(wall):.2f}, {statistics.median(wall):.2f}, {max(wall):.2f} "
              f"| {statistics.median(processor):.2f} | {max(memory):.0f} |")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__ + "\n  " + "\n  ".join(VARIANTS), formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    build = commands.add_parser("build")
    build.add_argument("file")
    build.add_argument("folder")
    runs = commands.add_parser("run")
    runs.add_argument("folder")
    runs.add_argument("input")
    runs.add_argument("--rounds", type=int, default=5)
    runs.add_argument("--other", type=float, default=0.5)
    runs.add_argument("--gc-threads", type=int)
    for command in (build, runs):
        command.add_argument("variants", nargs="*", metavar="VARIANT")
    given = parser.parse_args()
    chosen = given.variants or list(VARIANTS)
    if given.command == "build" and set(chosen) - set(VARIANTS):
        parser.error("no variant " + ", ".join(set(chosen) - set(VARIANTS)))
    if given.command == "build":
        os.makedirs(given.folder, exist_ok=True)
        for name in chosen:
            begun = time.monotonic()
            report = obt_extract_typed.write_program(given.file, os.path.join(given.folder, name), **VARIANTS[name])
            print(f"{name}: written in {time.monotonic() - begun:.1f} s; {report.splitlines()[0]}", flush=True)
    else:
        with open(given.input, "rb") as stream:
            measure(given.folder, chosen, stream.read(), given.rounds, given.other,
                    [] if given.gc_threads is None else ["--gcthreads", str(given.gc_threads)])
