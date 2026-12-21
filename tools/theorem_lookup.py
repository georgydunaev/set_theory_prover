"""Look up theorem exports, kernel evidence, and program inventory in sibling checkouts."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

from workspace_paths import sibling

PROVER = Path(__file__).resolve().parents[1]
SITE = Path(sibling("obeliskproofassistant.github.io")) / "generated"


def checkout_version(root, marker):
    """Identify a checkout head or the revision declared by an archived checkout."""
    version = {"path": str(root), "revision": None, "revision_source": None}
    if (root / ".git").exists():
        try:
            result = subprocess.run(["git", "-C", str(root), "rev-parse", "--verify", "HEAD"],
                                    text=True, capture_output=True)
        except FileNotFoundError:
            return version
        if result.returncode == 0:
            version.update(revision=result.stdout.strip(), revision_source="git HEAD")
    elif (root / marker).is_file():
        revision = (root / marker).read_text().strip()
        if re.fullmatch(r"[a-fA-F0-9]{7,64}", revision):
            version.update(revision=revision, revision_source=marker)
    return version


def export_metadata(directory):
    build = json.loads((directory / "BUILD.json").read_text())
    fingerprint = directory / "REPORT_FINGERPRINT.json"
    provenance = None
    digests = None
    if fingerprint.exists():
        provenance = json.loads(fingerprint.read_text())
        if not isinstance(provenance, dict) or not isinstance(provenance.get("sha256"), dict):
            raise ValueError(f"{fingerprint} has no report digest map")
        digests = provenance["sha256"]
    return {"site_checkout": checkout_version(directory.parent, "SITE_REVISION"),
            "export_build_commit": build.get("commit"),
            "fingerprint_sources": provenance.get("sources") if provenance else None}, digests


def exported_records(directory, metadata, digests):
    for kernel, file, key in (("MKTD1", "theory_db.json", "entries"),
                              ("MKTD3", "MKTD3_library.json", "theorems")):
        path = directory / file
        raw = path.read_bytes()
        if digests is not None and hashlib.sha256(raw).hexdigest() != digests.get(file):
            raise ValueError(f"{path} differs from its report fingerprint")
        data = json.loads(raw)
        for row in data[key]:
            fields = ("name", "num", "id", "legacy_id", "former_names", "title", "kind",
                      "status", "statement_unicode", "formula_unicode", "side_condition_unicode",
                      "axioms_used", "defs_used", "principles_used", "verification", "checker")
            yield {**{k: row[k] for k in fields if k in row}, "kernel": kernel,
                   "source": f"{path}#{row['id']}", "generator_input": data.get("source"),
                   **metadata}


def register_records():
    path = PROVER / "docs/generated/EVIDENCE_REGISTER.txt"
    kernel = None
    record = None
    for line_no, line in enumerate(path.read_text().splitlines(), 1):
        if line.startswith(("MKTD1 kernel rules", "MKTD3 term formers")):
            kernel = line.split()[0]
        elif kernel and re.match(r'^\w+  \[', line):
            if record:
                yield record
            record = {"name": line.split()[0], "kind": line.partition("[")[2].rstrip("]"),
                      "kernel": kernel, "source": f"{path}:{line_no}"}
        elif record and line.startswith("  ") and ":" in line:
            label, value = line.strip().split(":", 1)
            record[label] = value.strip()
    if record:
        yield record
    path = PROVER / "docs/generated/PROGRAM_FILES.md"
    for line_no, line in enumerate(path.read_text().splitlines(), 1):
        if line.startswith("| `"):
            name, role, description, loaders = line.strip("|").split("|", 3)
            yield {"name": name.strip(" `"), "kind": role.strip(), "description": description.strip(),
                   "loaded_by": loaders.strip(), "source": f"{path}:{line_no}"}


def rank(query, record):
    aliases = [str(record.get(k, "")).casefold() for k in ("name", "id", "legacy_id", "num", "title")]
    aliases.extend(s.casefold() for s in record.get("former_names", []))
    if query in aliases:
        return (3, 0)
    words = re.findall(r"[^\W_]+|[^\w\s]", query)
    names = " ".join(aliases)
    body = " ".join(str(v) for k, v in record.items()
                    if k not in ("source", "site_checkout", "fingerprint_sources", "export_build_commit")).casefold()
    if query in body:
        return (2, int(query in names))
    if words and all(w in body for w in words):
        return (1, sum(w in names for w in words))
    return (0, 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query", nargs="?")
    parser.add_argument("--exports", type=Path, default=SITE, help="directory containing both exports and BUILD.json")
    parser.add_argument("--provenance", action="store_true",
                        help="include checkout and producer revisions, even for an empty result or omitted query")
    args = parser.parse_args()
    directory = args.exports.resolve()
    query = (args.query or "").strip().casefold()
    if not query and (args.query is not None or not args.provenance):
        parser.error("enter a theorem, rule, file name, or phrase")
    try:
        metadata, digests = export_metadata(directory)
        prover = checkout_version(PROVER, "SOURCE_REVISION")
        records = list(exported_records(directory, metadata, digests))
        if query:
            records.extend(register_records())
    except (OSError, ValueError, KeyError) as error:
        parser.exit(1, f"Could not read lookup sources: {error}\n")
    ranked = [(rank(query, r), r) for r in records] if query else []
    ranked.sort(key=lambda pair: pair[0], reverse=True)
    matches = []
    for score, record in ranked[:5]:
        if score[0]:
            if "site_checkout" not in record:
                record["register_checkout"] = prover
            matches.append(record)
    result = matches
    if args.provenance:
        result = {"local_prover_checkout": prover, "selected_exports": {"path": str(directory), **metadata},
                  "matches": matches}
    print(json.dumps(result, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
