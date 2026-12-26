"""List the tier (pedestal gate or site run) of every Python regression module, and detect drift.

Refuses also a time limit below tests/time_limit.py (#8521).
"""

from collections import Counter
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]


def main():
    gate = (ROOT / "tools/verify_pedestals.sh").read_text()
    tiers = {
        "standard": re.findall(r"unittest discover[^\n]*? -p (test_\w+)\.py\b", gate),
    }
    # what reads the output of the export runs in the site run, after the export
    site_run = (ROOT / "tools/regen_site_detached.sh").read_text()
    tiers["site run"] = re.findall(r"unittest discover[^\n]*? -p (test_\w+)\.py\b", site_run)
    for variable, tier in (("FAST_TESTS", "standard"), ("SLOW_TESTS", "full")):
        group, = re.findall(rf'^{variable}="([^"]*)"', gate, re.MULTILINE)
        tiers.setdefault(tier, []).extend(group.split())
    expected = {p.stem for p in (ROOT / "tests").glob("test_*.py")}
    occurrences = Counter(name for names in tiers.values() for name in names)
    errors = sorted(name for name in expected | set(occurrences)
                    if name not in expected or occurrences[name] != 1)
    for name in errors:
        print(f"{name}: file exists={name in expected}, tier assignments={occurrences[name]}")
    least, = re.findall(r"^SECONDS = (\d+)", (ROOT / "tests/time_limit.py").read_text(), re.MULTILINE)
    short = [f"{p.name}:{n}: time limit {limit} s, the least is {least} s"
             for p in sorted((ROOT / "tests").glob("*.py"))
             for n, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1)
             for limit in re.findall(r"\btimeout *= *(\d+(?:\.\d+)?)\b", line)
             if float(limit) < float(least)]
    print("\n".join(short), end="\n" if short else "")
    if errors or short:
        return 1
    for tier, names in tiers.items():
        for name in sorted(names):
            print(f"{tier}\t{name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
