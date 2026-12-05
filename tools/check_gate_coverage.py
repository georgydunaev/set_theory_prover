"""List the kernel gate tier for every Python regression module, and detect drift."""

from collections import Counter
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]


def main():
    gate = (ROOT / "tools/verify_kernels.sh").read_text()
    tiers = {
        "standard": re.findall(r"unittest discover[^\n]*? -p (test_\w+)\.py\b", gate),
        "external (polyc and C linker, #8190)": ["test_sml_modules"],
    }
    for variable, tier in (("FAST_TESTS", "standard"), ("SLOW_TESTS", "full")):
        group, = re.findall(rf'^{variable}="([^"]*)"', gate, re.MULTILINE)
        tiers.setdefault(tier, []).extend(group.split())
    expected = {p.stem for p in (ROOT / "tests").glob("test_*.py")}
    occurrences = Counter(name for names in tiers.values() for name in names)
    errors = sorted(name for name in expected | set(occurrences)
                    if name not in expected or occurrences[name] != 1)
    if errors:
        for name in errors:
            print(f"{name}: file exists={name in expected}, tier assignments={occurrences[name]}")
        return 1
    for tier, names in tiers.items():
        for name in sorted(names):
            print(f"{tier}\t{name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
